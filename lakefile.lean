import Lake
open Lake DSL System

require smt from git "https://github.com/verse-lab/lean-smt.git" @ "7b2760192b0371b7d1f435baec3ae34e29151073"
require Loom from git "https://github.com/verse-lab/loom.git" @ "9652dc9c5f1bacb6346ccb4ea4eb35e741e87c85"
require VerifiedHAMT from git "https://github.com/verse-lab/VerifiedHAMT.git" @ "d70e672ab25429ae28c334823d5aa947b740cf5a"
require Lasso from git "https://github.com/verse-lab/Lasso.git" @ "221eed6f68db435a6336282cb78134ffa5bc0e6b"
require lentil from git "https://github.com/verse-lab/Lentil.git" @ "9659a16e2b4e1c234644e2ac930733b3841d1aec"

require batteries from git "https://github.com/leanprover-community/batteries" @ "v4.36.0"
require aesop from git "https://github.com/leanprover-community/aesop" @ "v4.36.0"

require proofwidgets from git "https://github.com/leanprover-community/ProofWidgets4" @ "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203"

package veil where
  preferReleaseBuild := true
  releaseRepo := "https://github.com/verse-lab/veil"
  extraDepTargets := #[`fetchRelease]

/-- Lake fetches dependency releases automatically; do the same for a fresh root checkout. -/
target fetchRelease pkg : Unit := do
  let job ← if pkg.isRoot && (← getTryCache) && !(← pkg.buildDir.pathExists) then
    pkg.optBuildCache.fetch
  else
    pure (Job.pure true)
  -- Fetching a cache must not change module hashes between root/dependency builds.
  job.mapM fun _ => setTrace nilTrace

-- Widget build configuration (adapted from ProofWidgets)
def widgetDir : FilePath := "widget"

nonrec def Lake.Package.widgetDir (pkg : Package) : FilePath :=
  pkg.dir / widgetDir

/-- The process that runs npm with `args` in `dir`. -/
def npmCommand (dir : FilePath) (args : Array String) : IO.Process.SpawnArgs :=
  -- Running `cmd := "npm.cmd"` directly fails on Windows sometimes
  -- so run in PowerShell instead
  if Platform.isWindows then
    {
      cmd := "powershell"
      args := #["-Command", "npm.cmd"] ++ args
      cwd := some dir
    }
  else
    {
      cmd := "npm"
      args
      cwd := some dir
    }

def Lake.Package.runNpmCommand (pkg : Package) (args : Array String) : LogIO Unit :=
  proc (npmCommand pkg.widgetDir args) (quiet := true)

input_file widgetPackageJson where
  path := widgetDir / "package.json"
  text := true

/-- The committed lockfile is an input, not an npm-generated build artifact.
This hashes its actual contents instead of trusting a generated `.hash` sidecar. -/
input_file widgetPackageLock where
  path := widgetDir / "package-lock.json"
  text := true

input_file widgetRollupConfig where
  path := widgetDir / "rollup.config.js"
  text := true

input_file widgetTsconfig where
  path := widgetDir / "tsconfig.json"
  text := true

/-- The TypeScript widget modules in `widget/src`. -/
input_dir widgetJsSrcs where
  path := widgetDir / "src"
  filter := .extension <| .mem #["ts", "tsx", "js", "jsx"]
  text := true

/-- Target to build all widget modules from `widgetJsSrcs`. -/
def widgetJsAllTarget (pkg : Package) (isDev : Bool) : FetchM (Job Unit) := do
  let srcs ← widgetJsSrcs.fetch
  let rollupConfig ← widgetRollupConfig.fetch
  let tsconfig ← widgetTsconfig.fetch
  let packageJson ← widgetPackageJson.fetch
  let widgetPackageLock ← widgetPackageLock.fetch
  srcs.bindM (sync := true) fun _ =>
  rollupConfig.bindM (sync := true) fun _ =>
  tsconfig.bindM (sync := true) fun _ =>
  packageJson.bindM (sync := true) fun _ =>
  widgetPackageLock.mapM fun _ => do
    -- Commit the production JavaScript and its trace, as ProofWidgets does, so
    -- unchanged widget sources never require npm, even without a release cache.
    let depTrace := mixTrace (← getTrace) (.ofHash (.ofHashable isDev) "isDev")
    let traceFile := pkg.widgetDir / "js" / "lake.trace"
    buildUnlessUpToDate traceFile depTrace traceFile do
      if let some msg := get_config? errorOnBuild then
        error msg
      -- Preserve the committed bundles if npm is missing or installation fails.
      pkg.runNpmCommand #["clean-install"]
      -- Remove outputs of deleted modules and previous development builds.
      for dir in #[pkg.widgetDir / "dist", pkg.widgetDir / "js"] do
        if ← dir.pathExists then
          IO.FS.removeDirAll dir
      pkg.runNpmCommand #["run", if isDev then "build-dev" else "build"]

target widgetJsAll pkg : Unit :=
  widgetJsAllTarget pkg (isDev := false)

target widgetJsAllDev pkg : Unit :=
  widgetJsAllTarget pkg (isDev := true)

@[default_target]
lean_lib «Veil» {
  globs := #[`Veil, .submodules `Veil]
  -- Library declarations do not depend on the build paths/bytes of native SMT
  -- plugins. OS-dependent IO runs when users invoke commands, not when these
  -- declarations are elaborated. Ignore native-library hashes for Lean artifacts;
  -- source and imported Lean artifact hashes still invalidate them normally.
  -- Keep this scoped to Veil: tests/examples execute commands during elaboration.
  platformIndependent := some true
  -- precompileModules := true
  needs := #[widgetJsAll]
}

/-- Run `lake -R -KverifyFieldViewCache=true build VeilTest Examples` to check
cached getters. Including the option in the build inputs invalidates artifacts
from an unchecked build. -/
def fieldViewCacheCheckOptions : Array Lean.LeanOption :=
  if get_config? verifyFieldViewCache == some "true" then
    #[⟨`weak.veil.action.debug.verifyFieldViewCache, true⟩]
  else #[]

/-- Re-elaborate action bodies with the previous state-write lowering and compare them. -/
def stateWriteScopeCheckOptions : Array Lean.LeanOption :=
  if get_config? verifyStateWriteScope == some "true" then
    #[⟨`weak.veil.action.debug.verifyStateWriteScope, true⟩]
  else #[]

@[test_driver]
lean_lib VeilTest {
  globs := #[Glob.submodules `VeilTest]
  leanOptions := #[⟨`weak.veil.smt.trust, false⟩] ++ fieldViewCacheCheckOptions ++ stateWriteScopeCheckOptions
}

lean_lib Examples {
  globs := #[.submodules `Examples]
  leanOptions := fieldViewCacheCheckOptions ++ stateWriteScopeCheckOptions
}

/-- Compile C emitted by Veil's execution commands using this workspace's native dependencies. -/
script veilModelCheckBuild args do
  let [sourceFile, buildDir] := args
    | throw <| IO.userError "usage: lake script run veilModelCheckBuild <source.lean> <build-directory>"
  let buildDir : FilePath := buildDir
  let ws ← getWorkspace
  let lean ← getLeanInstall
  let imports ← IO.ofExcept <| (← IO.FS.readFile (buildDir / "imports.json"))
    |> Lean.Json.parse |>.bind (Lean.fromJson? (α := Array Lean.Name))
  let sourceMod? := ws.findModuleBySrc? (FilePath.mk sourceFile |>.normalize)
  let pkg := sourceMod?.map (·.pkg) |>.getD ws.root
  let leanConfig : LeanConfig := sourceMod?.map (·.lib.config.toLeanConfig) |>.getD default
  let exeConfig : LeanExeConfig `ModelCheckerMain := {
    toLeanConfig := { leanConfig with buildType := .relWithDebInfo }
  }
  let exe : LeanExe := ⟨pkg, `ModelCheckerMain, exeConfig⟩
  let mut mods := #[]
  for name in imports do
    if let some mod := ws.findModule? name then
      mods := mods.push mod
    else unless ← (Lean.modToFilePath lean.leanLibDir name "olean").pathExists do
      throw <| IO.userError s!"cannot find a Lake module or toolchain library for '{name}'"
  let mut libs := mods.foldl (fun acc mod => acc.insert mod.lib) OrdHashSet.empty
  if let some mod := sourceMod? then
    libs := libs.insert mod.lib
  let _ ← ws.runBuild <| withRegisterJob s!"model-check:{buildDir.fileName.getD "ModelCheckerMain"}" do
    -- The emitted C uses an already elaborated environment. Re-elaborating an import
    -- here could change its definitions or run a nested check under our build lock.
    -- Fetch and await Lean artifacts without rebuilding, in the same job store used
    -- below, so native facets reuse these checked jobs rather than scheduling them again.
    -- Since Lean v4.36 a module's IR artifacts (the C among them) have a trace of their own.
    let readTraces (mod : Module) : FetchM (Option String × Option String) := do
      return ((← (IO.FS.readFile mod.traceFile).toBaseIO).toOption,
        (← (IO.FS.readFile mod.irTraceFile).toBaseIO).toOption)
    let importTraces ← mods.mapM readTraces
    for (mod, previousTrace) in mods.zip importTraces do
      let checked ← withTheReader BuildContext (fun ctx => { ctx with noBuild := true })
        mod.irArts.fetch
      unless (← checked.wait?).isSome do
        error s!"Imported Lean artifacts for '{mod.name}' need rebuilding. Run `lake build +{mod.name}` \
          in this workspace, then reload the importing file before compiling this check."
      -- `noBuild` may still restore cached artifacts. Do not link a different imported
      -- version into C emitted before that restoration.
      unless (← readTraces mod) == previousTrace do
        error s!"Imported Lean artifacts for '{mod.name}' changed during validation. \
          Reload the importing file before compiling this check."
    let c ← inputTextFile (buildDir / "ModelCheckerMain.c")
    -- Lake v4.35 dropped the include-dir argument of `buildLeanO`; the internal variant
    -- falls back to the toolchain's include directory, as `Module.leanIncludeDir?` did.
    let obj ← Internal.buildLeanO (buildDir / "ModelCheckerMain.o") c
      exe.root.weakLeancArgs exe.root.leancArgs
    let mut objs := #[obj]
    let mut dynlibs := #[]
    -- Mirrors the link-input collection in `LeanExe.recBuildExe`, which cannot be reused
    -- directly: it builds the root module's object from the root's `.lean` source and reads
    -- the root's imports from that source, whereas here the root is C emitted from the
    -- elaborator's environment and the imports come from `imports.json`. It also links into
    -- the package's shared `binDir`, where concurrent checks would overwrite each other.
    -- Lake does not expose the collection on its own, so keep this in sync with
    -- `recBuildExe` when updating the toolchain.
    for mod in mods do
      for facet in mod.nativeFacets exe.supportInterpreter do
        objs := objs.push (← facet.fetch mod)
    for lib in libs.toArray do
      for obj in lib.moreLinkObjs do
        objs := objs.push (← obj.fetchIn lib.pkg)
      for dynlib in lib.moreLinkLibs do
        dynlibs := dynlibs.push (← dynlib.fetchIn lib.pkg)
    -- Compile-time packages (in particular the SMT solver) are not native dependencies.
    let nativePkgs := libs.toArray.foldl (fun acc lib => acc.insert lib.pkg) OrdHashSet.empty
    for dep in nativePkgs.toArray do
      for lib in dep.externLibs do
        objs := objs.push (← lib.static.fetch)
    -- Library link inputs include package inputs, so different libraries can resolve
    -- to the same object. Collect first to retain every dependency's build trace.
    (Job.collectArray objs).bindM (sync := true) fun paths => do
      let mut seen : Std.HashSet FilePath := {}
      let mut unique := #[]
      for path in paths do
        let canonical ← IO.FS.realPath path
        unless seen.contains canonical do
          seen := seen.insert canonical
          unique := unique.push (Job.pure path)
      buildLeanExe (buildDir / exe.fileName) unique dynlibs
        exe.weakLinkArgs exe.linkArgs exe.sharedLean
  return 0

/--
Run performance tests with timeout enforcement.

USAGE:
  lake script run perftest

Runs all `.lean` files under `VeilTest/Performance/` and checks that each
completes within the timeout specified in its accompanying `.timeout` file
(in seconds). If no `.timeout` file exists, a default of 20 seconds is used.

Example `.timeout` file contents:
```
20
```
-/
script perftest do
  let perfDir : FilePath := "VeilTest" / "Performance"
  if !(← perfDir.pathExists) then
    IO.println "No VeilTest/Performance/ directory found."
    return 1
  let entries ← perfDir.readDir
  let tests := entries.filterMap fun e =>
    if e.path.extension = some "lean" then some e.path else none
  if tests.isEmpty then
    IO.println "No performance tests found in VeilTest/Performance/."
    return 0
  let lean ← getLean
  let env ← getAugmentedEnv
  let mut allPassed := true
  for test in tests do
    let timeoutSec ← readTimeout test
    IO.println s!"Running {test} (timeout: {timeoutSec}s) ..."
    let (timedOut, elapsedMs, exitCode, stdout, stderr) ←
      runWithTimeout lean.toString #[test.toString] env (timeoutSec * 1000)
    let elapsedSec := elapsedMs / 1000
    if timedOut then
      IO.println s!"  TIMEOUT after {elapsedSec}s (limit: {timeoutSec}s)"
      allPassed := false
    else if exitCode ≠ 0 then
      IO.println s!"  FAILED (exit code {exitCode}, {elapsedSec}s)"
      if !stderr.isEmpty then
        IO.println s!"  Stderr: {stderr.trimAscii}"
      allPassed := false
    else
      IO.println s!"  PASSED ({elapsedSec}s)"
      if !stdout.isEmpty then
        for line in stdout.trimAscii.toString.splitOn "\n" do
          IO.println s!"    {line}"
  return if allPassed then 0 else 1
where
  readTimeout (test : FilePath) : IO Nat := do
    let timeoutFile := test.withExtension "timeout"
    if ← timeoutFile.pathExists then
      let content ← IO.FS.readFile timeoutFile
      return content.trimAscii.toNat?.getD 20
    else return 120
  runWithTimeout (cmd : String) (args : Array String)
      (env : Array (String × Option String)) (timeoutMs : Nat)
      : IO (Bool × Nat × UInt32 × String × String) := do
    IO.println s!"  Executing: {cmd} {String.intercalate " " args.toList}"
    let child ← IO.Process.spawn {
      cmd := cmd
      args := args
      env := env
      stdout := .piped
      stderr := .piped
    }
    -- Read stdout/stderr in background tasks to avoid pipe deadlock
    let stdoutTask ← IO.asTask child.stdout.readToEnd
    let stderrTask ← IO.asTask child.stderr.readToEnd
    -- Track process completion via shared flag
    let doneRef ← IO.mkRef false
    let exitCodeRef ← IO.mkRef (0 : UInt32)
    let _ ← IO.asTask do
      let code ← child.wait
      exitCodeRef.set code
      doneRef.set true
    -- Poll until done or timeout
    let startTime ← IO.monoMsNow
    let mut timedOut := false
    repeat
      if ← doneRef.get then break
      IO.sleep 1000
      let elapsed := (← IO.monoMsNow) - startTime
      if elapsed > timeoutMs then
        timedOut := true
        child.kill
        break
    let exitCode ← exitCodeRef.get
    let stdout ← IO.ofExcept stdoutTask.get
    let stderr ← IO.ofExcept stderrTask.get
    let elapsed := (← IO.monoMsNow) - startTime
    return (timedOut, elapsed, exitCode, stdout, stderr)
