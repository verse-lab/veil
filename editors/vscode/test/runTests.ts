// The tests of the parts of the extension that do not use VS Code: `npm test`. The tests with
// binaries first build those of `fixtures/RunnerFixture.lean` with Lean, which needs `lake` and a
// built Veil. Set VEIL_SKIP_BINARY_TESTS=1 to skip them.
import * as assert from 'assert';
import { spawnSync } from 'child_process';
import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import * as React from 'react';
import { renderToStaticMarkup } from 'react-dom/server';
import {
  BUILT_PREFIX, BuildAfterRestart, ReportedMessage, Severity, buildStatus, findBuildCommands, findVeilModules, headerEndLine,
  importsOutOfDate, moduleLensLines, protocolQueryLine,
} from '../src/buildCommands';
import {
  IDE_PROTOCOL, LEGACY_IDE_PROTOCOL, compatibility, incompatibilityMessage, otherProtocolNotice,
} from '../src/compatibility';
import {
  ConfigTemplate, appendSeparator, configCommand, configFileFor, configHeader, importsModule, isOfModule, snippetText,
} from '../src/configTemplate';
import { ImportChanges } from '../src/importChanges';
import { findModelChecks } from '../src/modelCheckCommands';
import { Progress, StartReport, describeResult, modelCheckMetrics, parseProgressLine, parseStartLine } from '../src/protocol';
import { FORMAT_VERSION, ResultStore, RunSource, freshness, parseRunFile } from '../src/resultStore';
import { CheckerRun, parallelArgs, parseRunOptions } from '../src/runner';
import { HistoryPoint, ModuleSources, RunSnapshot, describeRun, recordHistory } from '../src/snapshot';
import { NoRun, RunView, RunViewProps } from '../webview/view';
import { pathToFileURL } from 'url';
import { fieldViewCacheCheckArgs, LeanServer } from './leanServer';

interface Test {
  name: string;
  run: () => void | Promise<void>;
}
const tests: Test[] = [];
const test = (name: string, run: Test['run']) => tests.push({ name, run });

// ---- Finding commands ----

test('finds commands and where they end', () => {
  const text = [
    'module',
    '#mc_config Foo { n := Fin 2 }',
    '  { limit := 2 }',
    '',
    '  #mc_config Bar.Baz {}',
    'def x := 1',
  ].join('\n');
  assert.deepStrictEqual(findBuildCommands(text), [
    { line: 1, character: 0, endLine: 3, module: 'Foo', command: '#mc_config Foo { n := Fin 2 } { limit := 2 }' },
    { line: 4, character: 2, endLine: 4, module: 'Bar.Baz', command: '#mc_config Bar.Baz {}' },
  ]);
});

test('leaves out commands in comments and strings', () => {
  const text = [
    '-- #mc_config InLineComment {}',
    '/- #mc_config InBlockComment {}',
    '#mc_config StillInBlockComment {}',
    '/- nested -/',
    '-/',
    '/-- A docstring',
    '#mc_config InDocstring {}',
    '-/',
    'def s := "',
    '#mc_config InString {}"',
    '#mc_config Real {}',
    'x #mc_config NotAtLineStart {}',
    '#mc_configs NotTheKeyword {}',
    '#model_check NotABuild {}',
  ].join('\n');
  assert.deepStrictEqual(findBuildCommands(text).map(site => site.module), ['Real']);
});

test('finds modules and the commands of them that a config file needs', () => {
  const text = [
    'veil module Paxos',            // 0
    'type node',
    '-- #gen_executable',
    '#gen_spec',                    // 3
    '#gen_executable -borrowArgs',  // 4
    'end Paxos',                    // 5
    '/- veil module InComment -/',
    'veil module Ring',             // 7
    'end Other',
  ].join('\n');
  assert.deepStrictEqual(findVeilModules(text), [
    { line: 0, character: 0, name: 'Paxos', genSpecLine: 3, genExecutableLine: 4, endLine: 5 },
    { line: 7, character: 0, name: 'Ring' },
  ]);
});

test('puts the second lens of a module above its #gen_executable, or above its #gen_spec until it has executable definitions', () => {
  const text = [
    'veil module Generated',  // 0
    '#gen_spec',
    '#gen_executable',        // 2
    'end Generated',
    'veil module NotYet',     // 4
    '#gen_spec',              // 5
    'end NotYet',
    'veil module NoSpec',     // 7
    'end NoSpec',
  ].join('\n');
  const [generated, notYet, noSpec] = findVeilModules(text);
  assert.deepStrictEqual(moduleLensLines(generated, true), [0, 2]);
  assert.deepStrictEqual(moduleLensLines(notYet, false), [4, 5]);
  // E.g. once Lean has processed its `#model_check`
  assert.deepStrictEqual(moduleLensLines(notYet, true), [4]);
  assert.deepStrictEqual(moduleLensLines(noSpec, false), [7]);
});

// ---- Config templates ----

test('finds each in-module check, including line comments and nested block comments', () => {
  const text = [
    'veil module Checks',
    '#gen_spec',
    '#model_check compiled',
    '  { node := Fin 2, NodeSet := OrdList _ }',
    '  { limit := (fun n => n + 1) 1 } (seenSet := HAMTMapShard)',
    '-- #model_check interpreted { node := Fin 3 }',
    '--   { limit := 3 } (sequential := true)',
    '/- EVAL',
    '  #model_check { node := Fin 4 } { limit := 4 }',
    '  /- #model_check { node := Fin 5 } -/',
    '-/',
    '-- -- #model_check{ node := Fin 6 }{}',
    'end Checks',
    '#model_check { node := Fin 7 }',
    'veil module Other',
    '-- #model_check {}',
    'end Other',
  ].join('\n');
  assert.deepStrictEqual(findModelChecks(text), [
    { line: 2, character: 0, moduleLine: 0, instantiation: '{ node := Fin 2, NodeSet := OrdList _ }', theory: '{ limit := (fun n => n + 1) 1 }', options: ['(seenSet := HAMTMapShard)'] },
    { line: 5, character: 3, moduleLine: 0, instantiation: '{ node := Fin 3 }', theory: '{ limit := 3 }' },
    { line: 8, character: 2, moduleLine: 0, instantiation: '{ node := Fin 4 }', theory: '{ limit := 4 }' },
    { line: 9, character: 5, moduleLine: 0, instantiation: '{ node := Fin 5 }' },
    { line: 11, character: 6, moduleLine: 0, instantiation: '{ node := Fin 6 }', theory: '{}' },
    { line: 15, character: 3, moduleLine: 14, instantiation: '{}' },
  ]);
});

test('keeps nested expressions and distinguishes options from theory and incomplete terms', () => {
  const text = [
    'veil module Checks',
    'def text := "',
    '#model_check {} {}',
    '"',
    'def raw := r#"',
    '#model_check {} {}',
    '"#',
    '#model_checks {} {}',
    'someText #model_check {} {}',
    '#model_check { node := Fin 2, value := ("}", \'}\', r#"}"#),',
    '  more := { xs := [1, 2], proof := by decide } /- ignore } -/ }',
    '  (makeTheory ⟨1, by decide⟩)',
    '#model_check myInstantiation (maxDepth := 10)',
    '-- #model_check ({ node := Fin 3 })',
    '--   ({ limit := 3 }) assumptions_hold_by decide',
    '#model_check { unfinished := Fin 2',
    '#model_check {} { unfinished := 2',
    '#model_check by exact {}',
    '#model_check namedInstantiation.{0} {}',
    'end Checks',
  ].join('\n');
  const checks = findModelChecks(text);
  assert.deepStrictEqual(checks.map(check => check.line), [9, 12, 13]);
  assert.ok(checks[0].instantiation.includes('value := ("}", \'}\', r#"}"#)'));
  assert.strictEqual(checks[0].theory, '(makeTheory ⟨1, by decide⟩)');
  assert.strictEqual(checks[1].instantiation, 'myInstantiation');
  assert.strictEqual(checks[1].theory, undefined);
  assert.deepStrictEqual(checks[1].options, ['(maxDepth := 10)']);
  assert.strictEqual(checks[2].instantiation, '({ node := Fin 3 })');
  assert.strictEqual(checks[2].theory, '({ limit := 3 })');
});

test('preserves checker options and their order while removing only runtime settings', () => {
  const text = [
    'veil module Checks',
    '#model_check {} {} (seenSet := HAMTMapShard) (fingerprintType := UInt64)',
    '  +sequential (parallelCfg := some { numSubTasks := 2 }) (maxDepth := 5)',
    '-- #model_check {}',
    '--   (sequential := false) (fingerprintType := (UInt64)) -sequential',
    '--   (seenSet := (fun fp => HAMTMapShard fp))',
    '/- #model_check {} {}',
    '  (config := { maxDepth := 7, sequential := true, parallelCfg := some {} })',
    '  (maxDepth := 3) (fingerprintType := UInt64)',
    '-/',
    '#model_check {} {} (config := namedConfig)',
    'end Checks',
  ].join('\n');
  const checks = findModelChecks(text);
  assert.strictEqual(checks.length, 4);
  assert.deepStrictEqual(checks[0].options,
    ['(seenSet := HAMTMapShard)', '(fingerprintType := UInt64)', '(maxDepth := 5)']);
  assert.strictEqual(checks[1].theory, undefined);
  assert.deepStrictEqual(checks[1].options,
    ['(fingerprintType := (UInt64))', '(seenSet := (fun fp => HAMTMapShard fp))']);
  assert.deepStrictEqual(checks[2].options, [
    '(config := { (({ maxDepth := 7, sequential := true, parallelCfg := some {} }) : Veil.ModelCheckerConfig) with sequential := false, parallelCfg := none })',
    '(maxDepth := 3)', '(fingerprintType := UInt64)',
  ]);
  assert.deepStrictEqual(checks[3].options, [
    '(config := { ((namedConfig) : Veil.ModelCheckerConfig) with sequential := false, parallelCfg := none })',
  ]);
});

test('keeps the columns of the lines of each term relative to each other', () => {
  const text = [
    'veil module Checks',
    // Fields separated by newlines must stay aligned, also when their term starts within its line
    '#model_check interpreted { block := Nat',
    '                           blockSet := Std.ExtTreeSet Nat } { natToBlock := id }',
    '-- #model_check',
    '--   { nodeset := ByzNSet (Fin 4)',
    '--     round := Fin 3 }',
    // The copy moves the first line of the value of `config` right, so its other lines too
    '#model_check {} {} (config := { maxDepth := 3',
    '                                sequential := true })',
    // A later line left of where its term starts stays there, relative to the first line
    '#model_check {} (mkTheory',
    '  1)',
    'end Checks',
  ].join('\n');
  const checks = findModelChecks(text);
  assert.deepStrictEqual(checks.map(check => check.instantiation), [
    '{ block := Nat\n  blockSet := Std.ExtTreeSet Nat }', '{ nodeset := ByzNSet (Fin 4)\n  round := Fin 3 }', '{}', '{}',
  ]);
  assert.deepStrictEqual(checks[2].options, [
    '(config := { (({ maxDepth := 3\n                 sequential := true }) : Veil.ModelCheckerConfig) with sequential := false, parallelCfg := none })',
  ]);
  assert.strictEqual(checks[3].theory, `${' '.repeat(14)}(mkTheory\n1)`);
  assert.strictEqual(snippetText(configCommand(template, checks[0])),
    '#mc_config CheckedElsewhere\n  { block := Nat\n    blockSet := Std.ExtTreeSet Nat }\n  { natToBlock := id }\n');
});

test('reads the words of comments as prose, and a name below a check at its column as the next command', () => {
  const text = [
    'veil module Checks',
    '-- #model_check { node := Fin 3 }',
    '-- this one takes about 5 minutes',
    '/-',
    '#model_check { node := Fin 4 }',
    'Takes about 5 minutes.',
    '-/',
    '-- #model_check takes too long',
    '-- #model_check { node := Fin 5 } myTheory',
    '#model_check { node := Fin 6 }',
    '',
    'sat trace {',
    '  any action',
    '}',
    '#model_check myInstantiation',
    '  myTheory',
    '#model_check { node := Fin 7 } myTheory (maxDepth := 2)',
    'end Checks',
  ].join('\n');
  assert.deepStrictEqual(findModelChecks(text), [
    { line: 1, character: 3, moduleLine: 0, instantiation: '{ node := Fin 3 }' },
    { line: 4, character: 0, moduleLine: 0, instantiation: '{ node := Fin 4 }' },
    { line: 8, character: 3, moduleLine: 0, instantiation: '{ node := Fin 5 }' },
    { line: 9, character: 0, moduleLine: 0, instantiation: '{ node := Fin 6 }' },
    { line: 14, character: 0, moduleLine: 0, instantiation: 'myInstantiation', theory: 'myTheory' },
    { line: 16, character: 0, moduleLine: 0, instantiation: '{ node := Fin 7 }', theory: 'myTheory', options: ['(maxDepth := 2)'] },
  ]);
});

test('reads an array literal on a later line as part of its term, and a quote of a comment as prose', () => {
  const text = [
    'veil module Checks',
    '#model_check { node := Fin 3 }',
    '  { xs :=',
    '      #[1, 2] }',
    '-- the 3" case:',
    '-- #model_check { node := Fin 3 } { s := "a" }',
    '/- 5" screens',
    '#model_check { node := Fin 4 }',
    '-/',
    'end Checks',
  ].join('\n');
  assert.deepStrictEqual(findModelChecks(text), [
    { line: 1, character: 0, moduleLine: 0, instantiation: '{ node := Fin 3 }', theory: '{ xs :=\n    #[1, 2] }' },
    { line: 5, character: 3, moduleLine: 0, instantiation: '{ node := Fin 3 }', theory: '{ s := "a" }' },
    { line: 7, character: 0, moduleLine: 0, instantiation: '{ node := Fin 4 }' },
  ]);
});

const template: ConfigTemplate = {
  module: 'CheckedElsewhere',
  import: 'VeilTest.Regression.ModelCheckBuildHelper',
  instantiation: [{ name: 'node', value: 'Fin 2' }, { name: 'NodeSet', value: '_' }],
  theory: [{ name: 'limit', value: '_' }],
};

test('writes the config file of a template, with placeholders for its values', () => {
  assert.strictEqual(configHeader(template), 'module\n\npublic import Veil\npublic import VeilTest.Regression.ModelCheckBuildHelper\n\n');
  const parts = configCommand(template);
  assert.deepStrictEqual(parts.filter(part => 'placeholder' in part), [{ placeholder: 'Fin 2' }, { placeholder: '_' }, { placeholder: '_' }]);
  assert.strictEqual(snippetText(parts),
    '#mc_config CheckedElsewhere\n  { node := Fin 2, NodeSet := _ }\n  { limit := _ }\n');
  // A module without sorts has an empty instantiation, and the theory is left out when it is empty
  assert.strictEqual(snippetText(configCommand({ ...template, instantiation: [], theory: [] })),
    '#mc_config CheckedElsewhere\n  {}\n');
});

test('writes a config from the selected check without replacing its expressions with holes', () => {
  const text = 'veil module CheckedElsewhere\n-- #model_check { node := Fin 3 } { limit := 2 } (seenSet := HAMTMapShard) (fingerprintType := UInt64)\nend CheckedElsewhere';
  const [source] = findModelChecks(text);
  const parts = configCommand(template, source);
  assert.deepStrictEqual(parts, [{ text: '#mc_config CheckedElsewhere\n  { node := Fin 3 }\n  { limit := 2 }\n  (seenSet := HAMTMapShard)\n  (fingerprintType := UInt64)\n' }]);
  assert.strictEqual(snippetText(configCommand(template, { instantiation: '{}' })), '#mc_config CheckedElsewhere\n  {}\n');
  assert.strictEqual(snippetText(configCommand(template, {
    instantiation: '{ node := Fin 2,\n  NodeSet := _ }', theory: '{ limit := by\n    exact 2 }',
  })), '#mc_config CheckedElsewhere\n  { node := Fin 2,\n    NodeSet := _ }\n  { limit := by\n      exact 2 }\n');
});

test('puts a new config file next to its module, and finds the configs of a module', () => {
  assert.strictEqual(configFileFor('/repo/Examples/Paxos.lean'), '/repo/Examples/PaxosMC.lean');
  assert.strictEqual(configFileFor('/repo/Examples/Paxos.lean', 2), '/repo/Examples/PaxosMC2.lean');
  assert.ok(isOfModule('Paxos', 'Paxos'));
  assert.ok(isOfModule('Paxos', 'Examples.Paxos'));
  assert.ok(isOfModule('Examples.Paxos', 'Paxos'));
  assert.ok(!isOfModule('Raft', 'Paxos'));
});

test('adds a config to an existing config file only when it imports the module, after an empty line', () => {
  const header = configHeader(template);
  assert.ok(importsModule(header, 'VeilTest.Regression.ModelCheckBuildHelper'));
  assert.ok(importsModule('module\r\n\r\nimport Veil\r\nimport A.B -- the model\r\n', 'A.B'));
  assert.ok(!importsModule(header, 'VeilTest.Regression'));
  assert.ok(!importsModule('module\n\n-- public import A.B\n', 'A.B'));
  assert.strictEqual(appendSeparator(header), '');
  assert.strictEqual(appendSeparator('#mc_config A {}\n'), '\n');
  assert.strictEqual(appendSeparator('#mc_config A {}\r\n'), '\n');
  assert.strictEqual(appendSeparator('#mc_config A {}'), '\n\n');
});

// ---- Build status ----

const site = { line: 1, character: 0, endLine: 3, module: 'Foo', command: '#mc_config Foo {}' };
const message = (line: number, severity: Severity, text: string): ReportedMessage => ({ line, severity, message: text });

test('a command is built once Lean reports its binary', () => {
  assert.deepStrictEqual(buildStatus(site, [message(1, 'information', `${BUILT_PREFIX}/tmp/a b/checker\n`)]),
    { kind: 'built', binary: '/tmp/a b/checker' });
});

test('an error in a command means that its binary was not built', () => {
  assert.deepStrictEqual(
    buildStatus(site, [message(1, 'information', `${BUILT_PREFIX}/tmp/old`), message(2, 'error', 'failed to synthesize')]),
    { kind: 'failed', message: 'failed to synthesize' });
});

test('the messages of other commands do not count', () => {
  assert.deepStrictEqual(
    buildStatus(site, [message(0, 'error', 'elsewhere'), message(4, 'information', `${BUILT_PREFIX}/tmp/other`)]),
    { kind: 'pending' });
});

test('an error in the header of a file means that none of its commands was built', () => {
  const text = [
    'module',
    '-- A comment',
    '/- The imports -/',
    'public import Veil',
    'import Foo.Bar',
    '',
    '/-- A docstring starts a command -/', // 6
    'def x := 1',
    '#mc_config Foo {}',
  ].join('\n');
  const headerEnd = headerEndLine(text);
  assert.strictEqual(headerEnd, 6);
  const [config] = findBuildCommands(text);
  // Lean processes no command after an error in the header
  assert.deepStrictEqual(buildStatus(config, [message(0, 'error', 'unknown module prefix')], headerEnd),
    { kind: 'failed', message: 'unknown module prefix' });
  // but goes on after an error in another command
  assert.deepStrictEqual(buildStatus(config, [message(7, 'error', 'unknown identifier')], headerEnd), { kind: 'pending' });
});

test('asks for the IDE protocol at the end of the header, not at the first command', () => {
  // A config file starts with a `#mc_config`, whose build Lean would wait for at its line
  const config = ['module', '', 'public import Veil', 'public import Foo', '', '#mc_config Foo {}'].join('\n');
  assert.strictEqual(protocolQueryLine(config), 4);
  const commented = ['module', 'public import Veil', '-- A comment', '#mc_config Foo {}'].join('\n');
  assert.strictEqual(protocolQueryLine(commented), 2);
  // Without a header, there is only the first command to ask at
  assert.strictEqual(protocolQueryLine('#mc_config Foo {}'), 0);
});

test('tells when Lean reports that the imports of a file are out of date', () => {
  // Once an import is saved, and when Lean opens a file with imports to rebuild
  assert.ok(importsOutOfDate([message(0, 'information',
    'Imports are out of date and should be rebuilt; use the "Restart File" command in your editor.')]));
  assert.ok(importsOutOfDate([message(0, 'error',
    'Imports are out of date and must be rebuilt; use the "Restart File" command in your editor.')]));
  assert.ok(!importsOutOfDate([message(0, 'error', 'unknown module prefix')]));
});

test('a restart ignores old success until Lean drops it, including when the binary is unchanged', () => {
  const rebuilt = new BuildAfterRestart();
  const built = { kind: 'built', binary: '/tmp/checker' } as const;
  assert.deepStrictEqual(rebuilt.observe(built), { kind: 'pending' });
  assert.deepStrictEqual(rebuilt.observe(built), { kind: 'pending' });
  assert.deepStrictEqual(rebuilt.observe({ kind: 'pending' }), { kind: 'pending' });
  assert.deepStrictEqual(rebuilt.observe(built), built);
});

test('a restart ignores old errors, and reports the errors of the rebuild', () => {
  const rebuilt = new BuildAfterRestart();
  // Lean reports the old messages again, e.g. once an import is saved
  assert.deepStrictEqual(rebuilt.observe({ kind: 'failed', message: 'Imports are out of date and must be rebuilt' }),
    { kind: 'pending' });
  assert.deepStrictEqual(rebuilt.observe({ kind: 'built', binary: '/tmp/old' }), { kind: 'pending' });
  assert.deepStrictEqual(rebuilt.observe({ kind: 'pending' }), { kind: 'pending' });
  const failed = { kind: 'failed', message: 'dependency build failed' } as const;
  assert.deepStrictEqual(rebuilt.observe(failed), failed);
});

test('tells whether the imports of a file may have changed since Lean read them', () => {
  const changes = new ImportChanges();
  assert.ok(changes.mayHaveChanged('config'), 'nothing is known of a file that Lean has not opened');
  changes.changed('model');
  changes.read('config');
  assert.ok(!changes.mayHaveChanged('config'), 'Lean reads the imports as they are');
  changes.changed('config');
  assert.ok(!changes.mayHaveChanged('config'), 'a file is not one of its imports');
  changes.changed('model');
  assert.ok(changes.mayHaveChanged('config'));
  changes.read('config');
  assert.ok(!changes.mayHaveChanged('config'), 'a restart reads the imports again');
  changes.closed('config');
  assert.ok(changes.mayHaveChanged('config'));
});

test('a config edit requires refresh even when its imports and command text are unchanged', () => {
  const changes = new ImportChanges();
  changes.read('config', changes.now(), 1);
  assert.ok(!changes.hasBeenEdited('config', 1), 'an unchanged config can reuse its binary');
  // A definition used by #mc_config changes, while Lean still reports the old success.
  changes.changed('config');
  assert.ok(!changes.mayHaveChanged('config'), 'the config is not one of its own imports');
  assert.ok(changes.hasBeenEdited('config', 2), 'the old success cannot justify the edited config');
  changes.read('config', changes.now(), 2);
  assert.ok(!changes.hasBeenEdited('config', 2), 'the refreshed version can be reused');
  assert.ok(changes.hasBeenEdited('config', 3), 'an edit during the refresh remains unacknowledged');
  changes.closed('config');
  assert.ok(changes.hasBeenEdited('config', 2), 'closing a file forgets its loaded version');
});

// ---- Output of binaries ----

/** A line of progress, as a binary prints it */
function progressLine(elapsedMs: number, distinctStates: number): string {
  return JSON.stringify({
    compilationStatus: { status: 'none' },
    details: { modelCheck: { metrics: {
      actionStats: [{ distinctStates, label: {
        $veil: 'ctor', type: 'M.Label', name: 'finish', args: [{ name: 'n', value: '0' }],
      }, statesGenerated: distinctStates }],
      allActionLabels: [], diameter: 1, distinctStates, history: [], queue: 2, statesFound: distinctStates,
    } } },
    elapsedMs, isCancelled: false, isRunning: true, startTimeMs: 3595464416, status: 'Running...',
  });
}

test('parses lines of progress', () => {
  const progress = parseProgressLine(progressLine(5, 3));
  assert.ok(progress);
  assert.strictEqual(modelCheckMetrics(progress)?.distinctStates, 3);
  assert.strictEqual(parseProgressLine('PANIC at foo'), undefined);
  assert.strictEqual(parseProgressLine('{"other": 1}'), undefined);
});

test('parses the start report', () => {
  const line = '{"start":{"actionLabels":["finish","reset"],"ideProtocol":1}}';
  assert.deepStrictEqual(parseStartLine(line), { actionLabels: ['finish', 'reset'], ideProtocol: 1 });
  // The binary of a Veil from before it reported its IDE protocol
  assert.deepStrictEqual(parseStartLine('{"start":{"actionLabels":["finish"]}}'), { actionLabels: ['finish'] });
  assert.strictEqual(parseProgressLine(line), undefined);
  assert.strictEqual(parseStartLine(progressLine(5, 3)), undefined);
});

test('describes results as Lean does', () => {
  assert.deepStrictEqual(describeResult({ result: 'no_violation_found', explored_states: 4 }),
    { kind: 'success', text: 'No violation (explored 4 states)' });
  assert.deepStrictEqual(
    describeResult({ result: 'found_violation', violation: { kind: 'safety_failure', violates: ['bounded'] } }),
    { kind: 'violation', text: 'Violation: safety_failure (violates: bounded)' });
  assert.strictEqual(describeResult({ error: 'boom' }).kind, 'error');
});

test('keeps a point of history about every second', () => {
  const history: HistoryPoint[] = [];
  for (const time of [0, 300, 600, 1200, 1500]) recordHistory(history, parseProgressLine(progressLine(time, 1)) as Progress);
  assert.deepStrictEqual(history.map(point => point.timeMs), [0, 1200, 1500]);
});

test('reads the options that the user types for a run', () => {
  const defaults = { thresholdToParallel: 20, numSubSteps: 1 };
  assert.deepStrictEqual(parseRunOptions('4', defaults, 8), ['4', '20', '1']);
  assert.deepStrictEqual(parseRunOptions(' 4 50 2 ', defaults, 8), ['4', '50', '2']);
  assert.deepStrictEqual(parseRunOptions('0', defaults, 8), ['8', '20', '1']);
  assert.deepStrictEqual(parseRunOptions('1 50', defaults, 8), []);
  for (const wrong of ['', 'four', '4 -1', '4 20 1 1', '4 20 0']) {
    assert.ok(!Array.isArray(parseRunOptions(wrong, defaults, 8)), `${JSON.stringify(wrong)} is not options`);
  }
});

test('passes the parallel settings as arguments', () => {
  assert.deepStrictEqual(parallelArgs(0, 20, 1, 8), ['8', '20', '1']);
  assert.deepStrictEqual(parallelArgs(4, 20, 2, 8), ['4', '20', '2']);
  assert.deepStrictEqual(parallelArgs(1, 20, 1, 8), []);
  assert.deepStrictEqual(parallelArgs(0, 20, 1, 1), []);
});

// ---- The Veil of a project ----

function assertSays(text: string, parts: string[]): void {
  for (const part of parts) assert.ok(text.includes(part), `${JSON.stringify(text)} does not say ${JSON.stringify(part)}`);
}

test('supports the Veil of a project only when it reports the IDE protocol of the extension', () => {
  assert.deepStrictEqual(compatibility(undefined), { kind: 'unknown' });
  assert.deepStrictEqual(compatibility(IDE_PROTOCOL), { kind: 'supported' });
  assert.deepStrictEqual(compatibility(IDE_PROTOCOL + 1), { kind: 'newerVeil', protocol: IDE_PROTOCOL + 1 });
  assert.deepStrictEqual(compatibility(IDE_PROTOCOL - 1), { kind: 'olderVeil', protocol: IDE_PROTOCOL - 1 });
  // What a Veil from before the IDE protocol gives stays version 1 when the protocol is bumped
  assert.strictEqual(LEGACY_IDE_PROTOCOL, 1);
});

test('tells how to get a Veil and an extension that fit', () => {
  const version = `0.${IDE_PROTOCOL}.4`;
  assertSays(incompatibilityMessage({ kind: 'newerVeil', protocol: IDE_PROTOCOL + 1 }, version), [
    'newer than this extension supports', `IDE protocol ${IDE_PROTOCOL + 1}`,
    `Veil Verifier ${version} supports IDE protocol ${IDE_PROTOCOL}`,
    `Update the extension to a version 0.${IDE_PROTOCOL + 1}.x`, '.lake/packages/veil/editors/vscode',
  ]);
  assertSays(incompatibilityMessage({ kind: 'olderVeil', protocol: IDE_PROTOCOL - 1 }, version), [
    'older than this extension supports', '"lake update veil"', `the latest version 0.${IDE_PROTOCOL - 1}.x`,
    'Install Specific Version...', 'auto update',
  ]);
});

// ---- Versions of the extension ----

const extensionRoot = path.resolve(__dirname, '../..');

/** Run `script` of the extension, as a copy in a new directory with `files` when given */
function runScript(script: string, args: string[] = [], files?: Record<string, string>, env?: NodeJS.ProcessEnv) {
  let file = path.join(extensionRoot, script);
  if (files) {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'veil-verifier-'));
    for (const [name, text] of Object.entries({ ...files, [script]: fs.readFileSync(file, 'utf8') })) {
      fs.mkdirSync(path.dirname(path.join(dir, name)), { recursive: true });
      fs.writeFileSync(path.join(dir, name), text);
    }
    file = path.join(dir, script);
  }
  return spawnSync(process.execPath, [file, ...args], { encoding: 'utf8', env: env ?? process.env });
}

test('the version of the extension is 0.N.x for the IDE protocol N that it supports', () => {
  const { version } = JSON.parse(fs.readFileSync(path.join(extensionRoot, 'package.json'), 'utf8')) as { version: string };
  assert.match(version, new RegExp(`^0\\.${IDE_PROTOCOL}\\.\\d+$`));
  // What `vscode:prepublish` checks before every package
  const check = runScript('checkVersion.mjs');
  assert.strictEqual(check.status, 0, check.stderr);
  const withVersion = (version: string) => runScript('checkVersion.mjs', [], {
    'package.json': JSON.stringify({ version }), 'src/compatibility.ts': 'export const IDE_PROTOCOL = 3;\n',
  });
  assert.strictEqual(withVersion('0.3.12').status, 0);
  for (const wrong of ['0.2.5', '0.4.0', '1.3.0']) {
    const rejected = withVersion(wrong);
    assert.strictEqual(rejected.status, 1, wrong);
    assertSays(rejected.stderr, [`${wrong}, must be 0.3.x`]);
  }
});

test('publishing bumps the patch version only', () => {
  // Without a PATH, a refusal that failed could not reach vsce
  for (const args of [['minor'], ['major'], ['0.2.0'], ['patch', 'minor']]) {
    const refused = runScript('publish.mjs', args, undefined, { PATH: '' });
    assert.strictEqual(refused.status, 1, args.join(' '));
    assertSays(refused.stderr, ['Publish with "patch" or without an argument']);
  }
});

// ---- The panel ----

function snapshot(fields: Partial<RunSnapshot>): RunSnapshot {
  return {
    module: 'Paxos', source: 'PaxosMC.lean:12', binary: '/tmp/checker', args: ['8', '20', '1'],
    status: 'running', startedAt: 0, history: [], ...fields,
  };
}

/** The panel for `run`, 63 seconds after it started */
function render(run: RunSnapshot): string {
  return renderToStaticMarkup(React.createElement(RunView, { run, now: 63_000 }));
}

function assertShows(html: string, texts: string[]): void {
  for (const text of texts) assert.ok(html.includes(text), `the panel does not show ${JSON.stringify(text)}`);
}

const point = (timeMs: number): HistoryPoint => ({ timeMs, diameter: 1, statesFound: 2, distinctStates: 2, queue: 1 });

test('the panel shows the progress of a running check', () => {
  const progress: Progress = {
    status: 'Running...', isRunning: true, isCancelled: false, elapsedMs: 60_000,
    details: { modelCheck: { metrics: {
      diameter: 7, statesFound: 123456, distinctStates: 65432, queue: 99,
      allActionLabels: ['send', 'decide', 'prepare'],
      actionStats: [
        { label: { $veil: 'ctor', type: 'Paxos.Label', name: 'send',
          args: [{ name: 'from', value: '0' }, { name: 'to', value: '1' }] },
          statesGenerated: 10, distinctStates: 5 },
        { label: { $veil: 'ctor', type: 'Paxos.Label', name: 'send',
          args: [{ name: 'from', value: '1' }, { name: 'to', value: '0' }] },
          statesGenerated: 4, distinctStates: 2 },
        { label: { $veil: 'ctor', type: 'Paxos.Label', name: 'decide', args: [] },
          statesGenerated: 0, distinctStates: 0 },
      ],
    } } },
  };
  assertShows(render(snapshot({ progress, history: [point(0), point(1000)] })), [
    'Paxos', 'PaxosMC.lean:12', 'Running...', 'Stop', '8 workers', 'Diameter:', '123,456', '65,432',
    'Elapsed time:', '1m 3.0s', 'Metrics History (2 samples, 1.0s)', 'Graph', 'Table', 'Copy JSON',
    'States Found', 'Queue Size', '<path class="chart-line"', 'Action Coverage (2 actions',
    '2 never enabled', 'Never enabled: decide, prepare', 'send', 'from=0, to=1',
  ]);
});

test('the panel sorts multiple action arguments numerically', () => {
  const progress = parseProgressLine(progressLine(1, 1))!;
  modelCheckMetrics(progress)!.actionStats = [[10, 1], [2, 10], [2, 2], [1, 10]].map(([previous, n]) => ({
    label: { $veil: 'ctor', type: 'M.Label', name: 'finishAfter',
      args: [{ name: 'previous', value: previous }, { name: 'n', value: n }] },
    statesGenerated: 1, distinctStates: 1,
  }));
  const html = render(snapshot({ progress }));
  const variants = [[1, 10], [2, 2], [2, 10], [10, 1]].map(([previous, n]) =>
    `<span>previous=${previous}, n=${n}</span>`);
  assertShows(html, variants);
  for (let i = 1; i < variants.length; i++) {
    assert.ok(html.indexOf(variants[i - 1]) < html.indexOf(variants[i]));
  }
});

test('the panel shows the result of a finished check with the widget of the infoview', () => {
  const violation = { result: 'found_violation', violation: { kind: 'safety_failure', violates: ['bounded'] } };
  const html = render(snapshot({ status: 'finished', endedAt: 5000, result: violation, args: [] }));
  assertShows(html, ['Done!', 'sequential', 'Safety Violation Found', 'Violated properties', 'bounded', 'No trace available']);
  assert.ok(!html.includes('>Stop<'));
  const success = { result: 'no_violation_found', explored_states: 4, termination_reason: { kind: 'explored_all_reachable_states' } };
  assertShows(render(snapshot({ status: 'finished', endedAt: 5000, result: success })),
    ['No Violation Found', 'Explored all reachable states (4)']);
});

test('the panel shows why a run failed or that it was stopped', () => {
  assertShows(render(snapshot({ status: 'failed', endedAt: 5000, error: 'The model checker exited with code 1.' })),
    ['Failed', 'exited with code 1']);
  assertShows(render(snapshot({ status: 'stopped', endedAt: 5000 })), ['Stopped']);
});

test('the panel says when no check has run', () => {
  assertShows(renderToStaticMarkup(React.createElement(NoRun)), ['#mc_config']);
});

test('the panel tells a saved run, or one from a file, from a run of this window', () => {
  const view = (props: Partial<RunViewProps>) => renderToStaticMarkup(React.createElement(RunView,
    { run: snapshot({ status: 'stopped', endedAt: 5000 }), now: 63_000, ...props }));
  const live = view({});
  assertShows(live, ['Export...', 'Full output']);
  assert.ok(!live.includes('Saved result'));
  const saved = view({ origin: 'saved' });
  assertShows(saved, ['Saved result', 'Export...']);
  assert.ok(!saved.includes('Full output'), 'the output channel has the run of this window only');
  assert.ok(!saved.includes('outdated'));
  assertShows(view({ origin: 'saved', outdated: true }), ['Saved result · outdated: the model or the config has changed']);
  assert.ok(!live.includes('utdated'));
  assertShows(view({ outdated: true }), ['Outdated: the model or the config has changed']);
  assertShows(view({ origin: 'file', fileName: 'paxos.json', canRunAgain: false }),
    ['Opened from paxos.json', '<button class="primary" disabled="">Check again</button>']);
  // A running check can be neither run again nor exported
  const running = view({ run: snapshot({}) });
  assertShows(running, ['<button class="primary" disabled="">Check again</button>']);
  assert.ok(!running.includes('Export...'));
});

test('the panel says when the binary of a run reported another IDE protocol', () => {
  const view = (ideProtocol?: number) => render(snapshot({ status: 'stopped', endedAt: 5000, ideProtocol }));
  const other = view(IDE_PROTOCOL + 1);
  assertShows(other, [`reported IDE protocol ${IDE_PROTOCOL + 1}`, 'may not show the run correctly']);
  for (const same of [IDE_PROTOCOL, undefined]) {
    assert.ok(!view(same).includes('IDE protocol'), `a run with protocol ${same}`);
    assert.strictEqual(otherProtocolNotice(same), undefined);
  }
});

test('the panel links the actions and properties of a run to their sources', () => {
  const label = { $veil: 'ctor', type: 'M.Label', name: 'finish', args: [{ name: 'n', value: 0 }] };
  const progress: Progress = {
    status: 'Done', isRunning: false, isCancelled: false, elapsedMs: 10,
    details: { modelCheck: { metrics: {
      diameter: 1, statesFound: 2, distinctStates: 2, queue: 0, allActionLabels: [],
      actionStats: [{ label, statesGenerated: 1, distinctStates: 1 }],
    } } },
  };
  const result = {
    result: 'found_violation', violation: { kind: 'safety_failure', violates: ['bounded'] },
    trace: { theory: {}, states: [
      { transition: 'after_init', index: 0, fields: { finished: [] } },
      { transition: label, index: 1, fields: { finished: ['0'] } },
    ] },
  };
  const location = (name: string, line: number) => ({ name, file: '/repo/M.lean', line, character: 0 });
  const sources = { actions: [location('after_init', 3), location('finish', 7)], properties: [location('bounded', 12)] };
  const run = snapshot({ status: 'finished', endedAt: 5000, progress, result });
  const link = (text: string) => `<a class="source-link" title="Go to the source">${text}</a>`;
  // The coverage, the steps of the trace, and the violated property
  assertShows(render({ ...run, sources }), [link('finish'), link('after_init'), link('finish(n = 0)'), link('bounded')]);
  // As in the infoview, nothing links without sources
  assert.ok(!render(run).includes('class="source-link"'));
});

test('trace links preserve leading underscores in source names without changing displayed labels', () => {
  for (const name of ['_start', '__start']) {
    const result = {
      result: 'found_violation', violation: { kind: 'safety_failure', violates: [] },
      trace: { theory: {}, states: [
        { transition: name, index: 0, fields: {} },
        { transition: { $veil: 'ctor', type: 'M.Label', name, args: [{ name: 'self', value: 1 }] },
          index: 1, fields: {} },
        { transition: { [name]: { self: 2 } }, index: 2, fields: {} },
      ] },
    };
    const sources = {
      actions: [{ name, file: '/repo/M.lean', line: 7, character: 0 }], properties: [],
    };
    const html = render({ ...snapshot({ status: 'finished', endedAt: 5000, result }), sources });
    const link = (text: string) => `<a class="source-link" title="Go to the source">${text}</a>`;
    assertShows(html, [link(name), link(`${name.slice(1)}(self = 1)`), link(`${name.slice(1)}(self = 2)`)]);
  }
});

test('describes how runs ended', () => {
  assert.deepStrictEqual(describeRun(snapshot({ status: 'failed', error: 'exited with code 1.\nPANIC' })),
    { kind: 'failed', text: 'Failed: exited with code 1.' });
  assert.strictEqual(describeRun(snapshot({ status: 'stopped' })).kind, 'stopped');
  assert.strictEqual(describeRun(snapshot({ status: 'finished', result: { result: 'no_violation_found', explored_states: 4 } })).kind,
    'success');
});

// ---- Saved runs ----

const finished = (endedAt: number) => snapshot({
  status: 'finished', endedAt, result: { result: 'no_violation_found', explored_states: 4 },
});
const sourceOf = (file: string, command = '#mc_config Paxos {}'): RunSource => ({ file, command });

function withStoreDir(run: (dir: string) => Promise<void>): () => Promise<void> {
  return async () => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'veil-results-'));
    try {
      await run(dir);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  };
}

test('saves the last run of each command, for the next window', withStoreDir(async dir => {
  const store = new ResultStore(dir);
  await store.save(sourceOf('file:///a.lean'), finished(1000));
  await store.save(sourceOf('file:///a.lean'), snapshot({ status: 'stopped', endedAt: 2000 }));
  await store.save(sourceOf('file:///b.lean'), finished(3000));
  const later = new ResultStore(dir);
  await later.load();
  assert.deepStrictEqual(later.summary(sourceOf('file:///a.lean')),
    { source: sourceOf('file:///a.lean'), binary: '/tmp/checker', outcome: 'stopped', text: 'Stopped', endedAt: 2000 });
  assert.strictEqual(later.summary(sourceOf('file:///a.lean', '#mc_config Paxos { n := 3 }')), undefined);
  assert.deepStrictEqual(later.newest()?.source, sourceOf('file:///b.lean'));
  assert.strictEqual((await later.read(sourceOf('file:///b.lean')))?.run.endedAt, 3000);
}));

test('keeps only the newest runs', withStoreDir(async dir => {
  const store = new ResultStore(dir, () => 2);
  for (const [i, file] of ['file:///a.lean', 'file:///b.lean', 'file:///c.lean'].entries()) {
    await store.save(sourceOf(file), finished(1000 * (i + 1)));
  }
  assert.strictEqual(store.summary(sourceOf('file:///a.lean')), undefined);
  assert.strictEqual(await store.read(sourceOf('file:///a.lean')), undefined);
  assert.deepStrictEqual(fs.readdirSync(dir).sort().filter(name => name !== 'index.json').length, 2);
}));

test('applies changed saved-result limits on the next save', withStoreDir(async dir => {
  let limit = 2;
  const store = new ResultStore(dir, () => limit);
  const a = sourceOf('file:///a.lean');
  const b = sourceOf('file:///a.lean', '#mc_config Paxos { n := 3 }');
  const c = sourceOf('file:///b.lean');
  await store.save(a, finished(1000));
  await store.save(b, finished(2000));
  limit = 3;
  await store.save(c, finished(3000));
  assert.ok(store.summary(a));
  limit = 1;
  assert.ok(store.summary(a));
  await store.save(b, finished(4000));
  assert.strictEqual(store.summary(a), undefined);
  assert.strictEqual(store.summary(c), undefined);
  assert.strictEqual(await store.read(a), undefined);
  assert.strictEqual(await store.read(c), undefined);
  const later = new ResultStore(dir);
  await later.load();
  assert.strictEqual(later.summary(a), undefined);
  assert.strictEqual(later.summary(c), undefined);
  assert.strictEqual((await later.read(b))?.run.endedAt, 4000);
}));

test('uses the default for invalid saved-result limits', withStoreDir(async dir => {
  let limit = 2;
  const store = new ResultStore(dir, () => limit);
  const a = sourceOf('file:///a.lean');
  const b = sourceOf('file:///b.lean');
  await store.save(a, finished(1000));
  for (limit of [0, -1, 1.5, NaN]) {
    await store.save(b, finished(2000));
    assert.ok(store.summary(a));
    assert.strictEqual((await store.read(a))?.run.endedAt, 1000);
    assert.strictEqual((await store.read(b))?.run.endedAt, 2000);
  }
}));

test('starts with no saved runs from an index it cannot read', withStoreDir(async dir => {
  fs.writeFileSync(path.join(dir, 'index.json'), '{ not json');
  const store = new ResultStore(dir);
  await store.load();
  assert.strictEqual(store.newest(), undefined);
  fs.writeFileSync(path.join(dir, 'index.json'), JSON.stringify({ formatVersion: FORMAT_VERSION + 1, runs: [] }));
  await store.load();
  assert.strictEqual(store.newest(), undefined);
}));

test('tells whether a saved run is of the binary that Lean builds now', () => {
  const built = (binary: string) => ({ kind: 'built' as const, binary });
  const saved = '/repo/.lake/model_checkers/MC_model_check_build_123';
  assert.strictEqual(freshness(saved, built(saved)), 'current');
  // The hash in the name is what counts, e.g. for a run exported on another machine
  assert.strictEqual(freshness(saved, built('/elsewhere/.lake/model_checkers/MC_model_check_build_123')), 'current');
  assert.strictEqual(freshness(saved, built('/repo/.lake/model_checkers/MC_model_check_build_456')), 'outdated');
  assert.strictEqual(freshness(saved, { kind: 'pending' }), 'unknown');
  assert.strictEqual(freshness(saved, { kind: 'failed', message: 'error' }), 'unknown');
  assert.strictEqual(freshness('', built(saved)), 'unknown');
  assert.strictEqual(freshness(undefined as unknown as string, built(saved)), 'unknown');
  // Lean builds from the old imports until the file is restarted
  assert.strictEqual(freshness(saved, built(saved), true), 'outdated');
  assert.strictEqual(freshness(saved, { kind: 'pending' }, true), 'outdated');
  assert.strictEqual(freshness('', built(saved), true), 'unknown');
});

test('opens exported runs, and the results that binaries print', () => {
  const exported = { formatVersion: FORMAT_VERSION, source: sourceOf('file:///a.lean'), run: finished(1000) };
  assert.deepStrictEqual(parseRunFile(JSON.stringify(exported), '/tmp/a.json', 0), exported);
  const printed = parseRunFile('{"result": "no_violation_found", "explored_states": 4}', '/tmp/ci-run.json', 7000);
  assert.strictEqual(printed?.source, undefined);
  assert.deepStrictEqual([printed?.run.module, printed?.run.status, printed?.run.endedAt], ['ci-run.json', 'finished', 7000]);
  assert.strictEqual(parseRunFile('{"other": 1}', '/tmp/x.json', 0), undefined);
  assert.strictEqual(parseRunFile('not json', '/tmp/x.json', 0), undefined);
});

// ---- Running binaries ----

const repoRoot = path.resolve(__dirname, '../../../..');
const fixture = path.join('editors', 'vscode', 'test', 'fixtures', 'RunnerFixture.lean');

/** The binaries of the fixture's commands, by the 1-based line of the command. Lean reports them as
 * the extension reads them, but through `lean --json` rather than as diagnostics. */
function buildFixture(): Map<number, string> {
  const lean = spawnSync('lake', ['env', 'lean', ...fieldViewCacheCheckArgs, '--json', fixture],
    { cwd: repoRoot, encoding: 'utf8', maxBuffer: 256 * 1024 * 1024 });
  if (lean.error) throw lean.error;
  const binaries = new Map<number, string>();
  const errors: string[] = [];
  for (const line of lean.stdout.split('\n')) {
    if (!line.startsWith('{')) continue;
    const reported = JSON.parse(line) as { severity: string; pos: { line: number }; data: string };
    if (reported.severity === 'information' && reported.data.startsWith(BUILT_PREFIX)) {
      binaries.set(reported.pos.line, reported.data.slice(BUILT_PREFIX.length).trim());
    } else if (reported.severity === 'error') {
      errors.push(reported.data);
    }
  }
  if (lean.status !== 0 || errors.length > 0) {
    throw new Error(`Lean could not build ${fixture}:\n${errors.join('\n')}\n${lean.stdout}\n${lean.stderr}`);
  }
  return binaries;
}

interface FixtureBinaries {
  small: string;
  large: string;
  violating: string;
}

let fixtureBinaries: Promise<FixtureBinaries> | undefined;
function binaries(): Promise<FixtureBinaries> {
  fixtureBinaries ??= (async () => {
    const byLine = buildFixture();
    const sites = findBuildCommands(fs.readFileSync(path.join(repoRoot, fixture), 'utf8'));
    const [small, large, violating] = sites.map(s => byLine.get(s.line + 1));
    if (!small || !large || !violating) {
      throw new Error(`Lean did not report the binaries of ${fixture}: ${JSON.stringify([...byLine])}`);
    }
    return { small, large, violating };
  })();
  return fixtureBinaries;
}

function within<T>(promise: Promise<T>, ms: number, what: string): Promise<T> {
  return Promise.race([
    promise,
    new Promise<T>((_, reject) => setTimeout(() => reject(new Error(`${what} took more than ${ms} ms`)), ms).unref()),
  ]);
}

if (process.env.VEIL_SKIP_BINARY_TESTS !== '1') {
  test('Lean builds configs copied from active and commented checks with their selected values', async () => {
    const model = [
      'veil module CheckedElsewhere',
      '#model_check compiled { node := Fin 2, NodeSet := _, Buffer := _ } { limit := 2 }',
      '  (seenSet := HAMTMapShard) (fingerprintType := UInt64)',
      '-- #model_check { node := Phase_IndT, NodeSet := _, Buffer := _ }',
      '--   { limit := 2 } (sequential := true) (fingerprintType := UInt64)',
      '--   (seenSet := HAMTMapShard)',
      '/- EVAL',
      '#model_check interpreted',
      '{ node := Fin 2,',
      '  NodeSet := _, Buffer := _ }',
      '{ limit := by',
      '    exact 1 }',
      '  (config := { maxDepth := 3, sequential := true, parallelCfg := some { numSubTasks := 7 } })',
      '  (seenSet := HAMTMapShard) (fingerprintType := UInt64)',
      '-/',
      // This check needs three transitions to violate its invariant, beyond the depth bound.
      '#model_check { node := Fin 3, NodeSet := _, Buffer := _ } { limit := 2 }',
      '  (config := (let cfg : Veil.ModelCheckerConfig := { maxDepth := 1, sequential := true }; cfg))',
      '  (seenSet := HAMTMapShard) (fingerprintType := UInt64)',
      // Fields separated by newlines stay aligned, although their term starts within its line
      '-- #model_check { node := Fin 2',
      '--                NodeSet := _',
      '--                Buffer := _ } { limit := 2 } (seenSet := HAMTMapShard) (fingerprintType := UInt64)',
      'end CheckedElsewhere',
    ].join('\n');
    const checks = findModelChecks(model);
    assert.strictEqual(checks.length, 5);
    assert.ok(checks.every(check => check.options?.includes('(seenSet := HAMTMapShard)') &&
      check.options.includes('(fingerprintType := UInt64)')));
    const source = configHeader(template) + checks.map(check => snippetText(configCommand(template, check))).join('\n');
    const lean = spawnSync('lake', ['env', 'lean', ...fieldViewCacheCheckArgs, '--json', '--stdin'],
      { cwd: repoRoot, input: source, encoding: 'utf8', maxBuffer: 4 * 1024 * 1024 });
    if (lean.error) throw lean.error;
    assert.strictEqual(lean.status, 0, lean.stdout + lean.stderr);
    const binaries = lean.stdout.split('\n').filter(line => line.startsWith('{'))
      .map(line => JSON.parse(line) as { severity: string; data: string })
      .filter(message => message.severity === 'information' && message.data.startsWith(BUILT_PREFIX))
      .map(message => message.data.slice(BUILT_PREFIX.length).trim());
    assert.strictEqual(binaries.length, checks.length, lean.stdout);
    for (const [i, binary] of binaries.entries()) {
      const outcome = await within(new CheckerRun({ binary, args: ['2', '1', '1'] }).outcome, 60_000, 'The copied check');
      assert.strictEqual(outcome.kind, 'finished');
      const result = (outcome as { result: { result: string } }).result;
      assert.strictEqual(result.result, i === 2 ? 'found_violation' : 'no_violation_found');
    }
  });

  for (const [name, args] of [['sequential', []], ['parallel', ['2', '1', '1']]] as const) {
    test(`a ${name} binary reports its result`, async () => {
      let start: StartReport | undefined;
      let progress: Progress | undefined;
      const run = new CheckerRun({ binary: (await binaries()).small, args: [...args] },
        { onStart: report => { start = report; }, onProgress: p => { progress = p; } });
      const outcome = await within(run.outcome, 60_000, 'The run');
      assert.strictEqual(outcome.kind, 'finished');
      const result = (outcome as { result: { result: string; explored_states: number } }).result;
      assert.deepStrictEqual([result.result, result.explored_states], ['no_violation_found', 4]);
      // The start report lists all actions, so the panel tells the one that was never enabled
      assert.deepStrictEqual(start?.actionLabels, ['finish', 'finishAfter', 'reset']);
      assert.strictEqual(start?.ideProtocol, IDE_PROTOCOL, 'the Veil of this checkout has the IDE protocol of its extension');
      assert.deepStrictEqual(progress && modelCheckMetrics(progress)?.allActionLabels, []);
      assertShows(render(snapshot({ progress, actionLabels: start?.actionLabels })),
        ['Never enabled: reset', 'finishAfter', '<span>previous=0, n=1</span>', '<span>previous=1, n=0</span>']);
    });
  }

  test('a binary reports a violation with its trace, which the panel shows', async () => {
    const outcome = await within(new CheckerRun({ binary: (await binaries()).violating, args: [] }).outcome,
      60_000, 'The run');
    assert.strictEqual(outcome.kind, 'finished');
    const result = (outcome as { result: { result: string; violation: { violates: string[] }; trace: { states: unknown[] } } }).result;
    assert.deepStrictEqual([result.result, result.violation.violates, result.trace.states.length],
      ['found_violation', ['bounded'], 3]);
    const html = render(snapshot({ status: 'finished', endedAt: 5000, result }));
    assertShows(html,
      // The theory section starts collapsed
      ['Safety Violation Found', 'bounded', 'finished', 'Theory', '3 states in trace']);
    assert.match(html, /finishAfter\((?:previous = 0, n = 1|previous = 1, n = 0)\)/);
  });

  test('a run stops once its stdin is closed', async () => {
    let progress: Progress | undefined;
    let reported!: () => void;
    const firstProgress = new Promise<void>(resolve => { reported = resolve; });
    const run = new CheckerRun({ binary: (await binaries()).large, args: [] }, {
      onProgress: p => {
        progress = p;
        reported();
      },
    });
    await within(firstProgress, 60_000, 'The first progress');
    const stoppedAt = Date.now();
    run.stop();
    const outcome = await within(run.outcome, 10_000, 'The stop');
    assert.strictEqual(outcome.kind, 'stopped');
    // Well before `stop` would kill the binary
    assert.ok(Date.now() - stoppedAt < 1500, `the binary took ${Date.now() - stoppedAt} ms to exit`);
    assert.ok((progress && modelCheckMetrics(progress)?.distinctStates || 0) > 0);
  });

  test('Lean says the IDE protocol of Veil at the end of the imports, to a request for its kind only', async () => {
    const server = new LeanServer(repoRoot);
    try {
      const initialized = await within(server.request('initialize',
        { processId: process.pid, rootUri: pathToFileURL(repoRoot).href, capabilities: {} }), 60_000, 'Starting Lean');
      const kinds = (initialized as { capabilities: { codeActionProvider: { codeActionKinds: string[] } } })
        .capabilities.codeActionProvider.codeActionKinds;
      assert.ok(kinds.some(kind => 'refactor.veil.ideProtocol'.startsWith(`${kind}.`)),
        'VS Code must select the Lean code action provider');
      server.notify('initialized', {});
      const file = path.join(repoRoot, 'VeilTest', 'Regression', 'ModelCheckBuildHelper.lean');
      const uri = pathToFileURL(file).href;
      const text = fs.readFileSync(file, 'utf8');
      server.notify('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version: 1, text } });
      // As the extension asks: at the end of the imports, without waiting for any command
      const line = protocolQueryLine(text);
      type Action = { kind?: string; command?: { command: string; arguments: unknown[] } };
      const actionsFor = async (only?: string[]) => await within(server.request('textDocument/codeAction', {
        textDocument: { uri },
        range: { start: { line, character: 0 }, end: { line, character: text.split('\n')[line].length } },
        context: { diagnostics: [], ...(only ? { only } : {}) },
      }), 600_000, 'Answering at the end of the imports') as Action[];
      const ofProtocol = (actions: Action[]) => actions.filter(action => action.kind === 'refactor.veil.ideProtocol');
      const actions = ofProtocol(await actionsFor(['refactor.veil.ideProtocol']));
      assert.strictEqual(actions.length, 1);
      assert.strictEqual(actions[0].command?.command, 'veil.ideProtocol');
      assert.deepStrictEqual(actions[0].command.arguments, [{ ideProtocol: IDE_PROTOCOL }],
        'the Veil of this checkout has the IDE protocol of its extension');
      assert.deepStrictEqual(ofProtocol(await actionsFor()), [], 'the menus of the editor do not show it');
      // What the extension asks there of a Veil from before the IDE protocol, which this Veil still answers
      const legacy = (await actionsFor(['refactor.veil.executableModules']))
        .find(action => action.command?.command === 'veil.modelCheck.executableModules');
      assert.ok(Array.isArray(legacy?.command?.arguments[0]));
    } finally {
      await server.close();
    }
  });

  test('Lean gives the config template of a module, to a request for its kind only', async () => {
    const server = new LeanServer(repoRoot);
    try {
      const initialized = await within(server.request('initialize',
        { processId: process.pid, rootUri: pathToFileURL(repoRoot).href, capabilities: {} }), 60_000, 'Starting Lean');
      const kinds = (initialized as { capabilities: { codeActionProvider: { codeActionKinds: string[] } } })
        .capabilities.codeActionProvider.codeActionKinds;
      assert.ok(kinds.some(kind => 'refactor.veil.modelCheckConfig' === kind ||
        'refactor.veil.modelCheckConfig'.startsWith(`${kind}.`)), 'VS Code must select the Lean code action provider');
      server.notify('initialized', {});
      const file = path.join(repoRoot, 'VeilTest', 'Regression', 'ModelCheckBuildHelper.lean');
      const uri = pathToFileURL(file).href;
      const text = fs.readFileSync(file, 'utf8');
      server.notify('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version: 1, text } });
      await within(server.request('textDocument/waitForDiagnostics', { uri, version: 1 }), 600_000, 'Processing the module');
      const line = findVeilModules(text).find(m => m.name === 'CheckedElsewhere')?.genExecutableLine;
      assert.ok(line !== undefined);
      // The whole line, as the extension asks: Lean answers with the command that ends at the end of
      // the range or after it
      const lineEnd = text.split('\n')[line].length;
      const actionsFor = async (only?: string[]) => (await server.request('textDocument/codeAction', {
        textDocument: { uri },
        range: { start: { line, character: 0 }, end: { line, character: lineEnd } },
        context: { diagnostics: [], ...(only ? { only } : {}) },
      }) as { kind?: string; command?: { command: string; arguments: unknown[] } }[])
        .filter(action => action.kind === 'refactor.veil.modelCheckConfig');
      const [action] = await actionsFor(['refactor.veil.modelCheckConfig']);
      assert.strictEqual(action?.command?.command, 'veil.modelCheck.createConfig');
      assert.deepStrictEqual(action.command.arguments, [{
        import: 'VeilTest.Regression.ModelCheckBuildHelper',
        instantiation: [{ name: 'node', value: '_' }, { name: 'NodeSet', value: '_' }, { name: 'Buffer', value: '_' }],
        module: 'CheckedElsewhere',
        theory: [{ name: 'limit', value: '_' }],
      }, uri]);
      assert.deepStrictEqual(await actionsFor(), [], 'the menus of the editor do not show it');
    } finally {
      await server.close();
    }
  });

  test('Lean reports executable definitions after direct, indirect, and macro generation, and forgets removed commands', async () => {
    const server = new LeanServer(repoRoot);
    try {
      await within(server.request('initialize',
        { processId: process.pid, rootUri: pathToFileURL(repoRoot).href, capabilities: {} }), 60_000, 'Starting Lean');
      server.notify('initialized', {});
      const uri = pathToFileURL(path.join(repoRoot, 'VeilTest', 'Regression', 'GenExecutable.lean')).href;
      const header = [
        'module', 'public import Veil', 'veil module ExecutableHint',
        'individual flag : Bool', 'after_init { flag := false }', 'action toggle { flag := !flag }', '#gen_spec',
      ];
      let version = 0;
      for (const [command, generated] of [
        ['', false],
        ['#gen_executable', true],
        ['#model_check interpreted {} {} (sequential := true)', true],
        ['#simulate interpreted {} {} (seed := 1) (numTraces := 1) (maxSteps := 1)', true],
        ['macro "#generate_test_executable" : command => `(command| #gen_executable)\n#generate_test_executable', true],
        ['#model_check interpreted {} {} (maxDepth := true)', false],
        ['-- #gen_executable', false],
      ] as const) {
        const text = [...header, command, 'end ExecutableHint'].join('\n');
        if (++version === 1) {
          server.notify('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version, text } });
        } else {
          server.notify('textDocument/didChange', { textDocument: { uri, version }, contentChanges: [{ text }] });
        }
        await within(server.request('textDocument/waitForDiagnostics', { uri, version }), 60_000, `Processing ${command}`);
        const actionsAt = async (line: number, kind: string) => await server.request('textDocument/codeAction', {
          textDocument: { uri },
          range: { start: { line, character: 0 }, end: { line, character: text.split('\n')[line].length } },
          context: { diagnostics: [], only: [kind] },
        }) as { command?: { command: string; arguments: unknown[] } }[];
        const namesAt = async (line: number) => (await actionsAt(line, 'refactor.veil.executableModules'))
          .find(action => action.command?.command === 'veil.modelCheck.executableModules')?.command?.arguments[0];
        assert.deepStrictEqual(await namesAt(header.length - 1), [], 'the #gen_spec snapshot precedes generation');
        const endLine = text.split('\n').length - 1;
        assert.deepStrictEqual(await namesAt(endLine), generated ? ['ExecutableHint'] : [], command);
        const templates = (await actionsAt(endLine, 'refactor.veil.modelCheckConfig'))
          .filter(action => action.command?.command === 'veil.modelCheck.createConfig');
        assert.strictEqual(templates.length, generated ? 1 : 0, command);
        if (generated) assert.deepStrictEqual(templates[0].command?.arguments[0], {
          module: 'ExecutableHint', import: 'VeilTest.Regression.GenExecutable', instantiation: [], theory: [],
        });
      }
    } finally {
      await server.close();
    }
  });

  test('Lean gives no import for a file outside the Lake libraries', async () => {
    const server = new LeanServer(repoRoot);
    try {
      await within(server.request('initialize',
        { processId: process.pid, rootUri: pathToFileURL(repoRoot).href, capabilities: {} }), 60_000, 'Starting Lean');
      server.notify('initialized', {});
      const file = path.join(repoRoot, fixture);
      const uri = pathToFileURL(file).href;
      const source = fs.readFileSync(file, 'utf8');
      const site = findVeilModules(source)[0];
      const text = source.split('\n').slice(0, site.endLine! + 1).join('\n');
      server.notify('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version: 1, text } });
      await within(server.request('textDocument/waitForDiagnostics', { uri, version: 1 }), 600_000, 'Processing the module');
      const line = site.genExecutableLine!;
      const actions = await server.request('textDocument/codeAction', {
        textDocument: { uri },
        range: { start: { line, character: 0 }, end: { line, character: text.split('\n')[line].length } },
        context: { diagnostics: [], only: ['refactor.veil.modelCheckConfig'] },
      }) as { command?: { command: string; arguments: [ConfigTemplate, string] } }[];
      const action = actions.find(action => action.command?.command === 'veil.modelCheck.createConfig');
      assert.ok(action?.command);
      assert.deepStrictEqual(action.command.arguments, [{
        import: null,
        instantiation: [{ name: 'node', value: '_' }, { name: 'NodeSet', value: '_' }],
        module: 'RunnerFixture',
        theory: [{ name: 'limit', value: '_' }],
      }, uri]);
    } finally {
      await server.close();
    }
  });

  test('Lean says where the declarations of the module of a config are', async () => {
    const server = new LeanServer(repoRoot);
    try {
      await within(server.request('initialize',
        { processId: process.pid, rootUri: pathToFileURL(repoRoot).href, capabilities: {} }), 60_000, 'Starting Lean');
      server.notify('initialized', {});
      const file = path.join(repoRoot, fixture);
      const uri = pathToFileURL(file).href;
      const lines = fs.readFileSync(file, 'utf8').split('\n');
      // The module, and a config command for it, which builds as the first one of the fixture does
      const moduleEnd = findVeilModules(lines.join('\n'))[0].endLine!;
      const command = '#mc_config RunnerFixture { node := Fin 2, NodeSet := _ } { limit := 2 }';
      const text = [...lines.slice(0, moduleEnd + 1), '', command].join('\n');
      server.notify('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version: 1, text } });
      await within(server.request('textDocument/waitForDiagnostics', { uri, version: 1 }), 600_000, 'Processing the config');
      const line = moduleEnd + 2;
      const actions = await server.request('textDocument/codeAction', {
        textDocument: { uri },
        range: { start: { line, character: 0 }, end: { line, character: command.length } },
        context: { diagnostics: [], only: ['refactor.veil.modelCheckSources'] },
      }) as { command?: { command: string; arguments: [ModuleSources] } }[];
      const sources = actions.find(action => action.command?.command === 'veil.modelCheck.sources')?.command?.arguments[0];
      assert.ok(sources);
      const lineOf = (start: string) => lines.findIndex(l => l.startsWith(start));
      const expected = (name: string, start: string) => ({ name, file, line: lineOf(start), character: 0 });
      assert.deepStrictEqual(sources, {
        actions: [expected('after_init', 'after_init'), expected('finish', 'action finish '),
          expected('finishAfter', 'action finishAfter'), expected('reset', 'action reset')],
        properties: [expected('bounded', 'invariant [bounded]')],
      });
    } finally {
      await server.close();
    }
  });

  test('Lean reports that the imports of a file are out of date once one of them is saved', async () => {
    const server = new LeanServer(repoRoot);
    try {
      await within(server.request('initialize',
        { processId: process.pid, rootUri: pathToFileURL(repoRoot).href, capabilities: {} }), 60_000, 'Starting Lean');
      server.notify('initialized', {});
      const regression = path.join(repoRoot, 'VeilTest', 'Regression');
      const imported = pathToFileURL(path.join(regression, 'ModelCheckBuildHelper.lean')).href;
      const uri = pathToFileURL(path.join(regression, 'ModelCheckBuild.lean')).href;
      // Only the header, so that no model checker is built
      const text = 'module\n\npublic import VeilTest.Regression.ModelCheckBuildHelper\n';
      server.notify('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version: 1, text } });
      await within(server.request('textDocument/waitForDiagnostics', { uri, version: 1 }), 600_000, 'Processing the file');
      const published = server.notification<{
        uri: string;
        diagnostics: { range: { start: { line: number } }; severity: number; message: string }[];
      }>('textDocument/publishDiagnostics', params => params.uri === uri && params.diagnostics.length > 0);
      // The file tells Lean its imports in the background, so saving one may come before Lean knows
      const save = () => server.notify('textDocument/didSave', { textDocument: { uri: imported } });
      save();
      const saving = setInterval(save, 1000);
      const { diagnostics } = await within(published, 60_000, 'Reporting the saved import')
        .finally(() => clearInterval(saving));
      const severities: Severity[] = ['error', 'warning', 'information', 'hint'];
      const messages = diagnostics.map(d => ({ line: d.range.start.line, severity: severities[d.severity - 1], message: d.message }));
      assert.ok(importsOutOfDate(messages), JSON.stringify(messages));
    } finally {
      await server.close();
    }
  });

  test('unfinished configs report their input holes without compiling a broken main', () => {
    const cases = [
      {
        command: '#mc_config CheckedElsewhere { node := Fin 2, NodeSet := _, Buffer := _ } { limit := _ }',
        hole: 'limit := _',
        messages: ["don't know how to synthesize placeholder"],
        goal: '⊢ Nat',
      },
      {
        command: '#mc_config CheckedElsewhere { node := _, NodeSet := _, Buffer := _ } { limit := 2 }',
        hole: 'node := _',
        messages: ["don't know how to synthesize placeholder", 'typeclass instance problem is stuck'],
        goal: '⊢ Type',
      },
      {
        command: '#mc_config CheckedElsewhere { node := Fin 2, NodeSet := _, Buffer := _ } _',
        hole: '} _',
        messages: ["don't know how to synthesize placeholder"],
        goal: '⊢ Theory',
      },
      {
        command: '#mc_config CheckedElsewhere _ { limit := true }',
        hole: 'CheckedElsewhere _',
        messages: ["don't know how to synthesize placeholder", 'Type mismatch'],
        goal: '⊢ Instantiation',
      },
    ];
    const header = 'module\n\npublic import Veil\npublic import VeilTest.Regression.ModelCheckBuildHelper\n\n';
    const source = header + cases.map(item => item.command).join('\n');
    const lean = spawnSync('lake', ['env', 'lean', ...fieldViewCacheCheckArgs, '--json', '--stdin'],
      { cwd: repoRoot, input: source, encoding: 'utf8', maxBuffer: 4 * 1024 * 1024 });
    if (lean.error) throw lean.error;
    assert.strictEqual(lean.status, 1);
    assert.doesNotMatch(lean.stdout + lean.stderr, /PANIC|Compilation failed|declaration has metavariables/);
    const errors = lean.stdout.split('\n').filter(line => line.startsWith('{'))
      .map(line => JSON.parse(line) as { severity: string; data: string; pos: { line: number; column: number }; endPos: { column: number } })
      .filter(message => message.severity === 'error');
    assert.strictEqual(errors.length, cases.reduce((total, item) => total + item.messages.length, 0), lean.stdout);
    cases.forEach(item => {
      const line = source.split('\n').indexOf(item.command) + 1;
      const diagnostics = errors.filter(error => error.pos.line === line);
      assert.strictEqual(diagnostics.length, item.messages.length, lean.stdout);
      item.messages.forEach((message, index) => {
        assert.ok(diagnostics[index].data.startsWith(message), diagnostics[index].data);
      });
      assert.ok(diagnostics[0].data.includes(item.goal), diagnostics[0].data);
      const column = item.command.indexOf(item.hole) + item.hole.length - 1;
      assert.deepStrictEqual(diagnostics[0].pos, { line, column });
      assert.strictEqual(diagnostics[0].endPos.column, column + 1);
    });
  });

  test('a binary that cannot run fails', async () => {
    const outcome = await new CheckerRun({ binary: path.join(repoRoot, 'no-such-binary'), args: [] }).outcome;
    assert.strictEqual(outcome.kind, 'failed');
  });
}

async function main(): Promise<void> {
  let failures = 0;
  for (const { name, run } of tests) {
    try {
      await run();
      console.log(`ok   ${name}`);
    } catch (e) {
      failures++;
      console.log(`FAIL ${name}\n${e instanceof Error ? e.stack : e}`);
    }
  }
  console.log(failures === 0 ? `All ${tests.length} tests passed` : `${failures} of ${tests.length} tests failed`);
  process.exit(failures === 0 ? 0 : 1);
}

void main();
