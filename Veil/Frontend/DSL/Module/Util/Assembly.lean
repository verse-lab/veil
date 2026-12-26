module

public meta import Veil.Frontend.DSL.Module.Util.ExecutionWorkflow

public meta section

open Lean Elab Command

register_option veil.assembly.proofOnly : Bool := {
  defValue := false
  descr := "Capture an assembly proof target without compiling or executing a native checker."
}

register_option veil.assembly.workspaceDir : String := {
  defValue := "assembly"
  descr := "Directory for generated assembly proof workspaces. Use an empty string to disable generation."
}

namespace Veil.Assembly

/-- Generate the theorem and starter files once. Re-elaboration checks the
fixed inputs and leaves the agent's implementation and proofs alone. -/
def workspace (folder : System.FilePath) (decl : Name) (isTemporal : Bool)
    (manual : String) : CommandElabM String := do
  let dir := veil.assembly.workspaceDir.get (← getOptions)
  if dir.isEmpty then return manual
  let task := System.FilePath.mk dir / (decl.toString ++ if isTemporal then "-scc-product" else "")
  let args := #["-B", (folder / "workspace.py").toString, ← getFileName, decl.toString,
    "--out", task.toString] ++ (if isTemporal then #["--temporal"] else #[])
  try
    let result ← IO.Process.output { cmd := "python3", args }
    if result.exitCode == 0 then return result.stdout.trimAscii.toString
    logWarning m!"Could not prepare assembly workspace {task}. {result.stderr.trimAscii.toString}"
  catch e =>
    logWarning m!"Could not prepare assembly workspace {task}. {e.toMessageData}"
  return manual

/-- Mach-O conditional branches on AArch64 require local targets.
The branch instructions put the target at the end of the line. -/
private def appleLabels (code : String) : String := Id.run do
  let lines := code.splitOn "\n"
  let labels := lines.filterMap fun line =>
    if line.endsWith ":" && line != "_lasso_scc:" then some (line.dropEnd 1).toString else none
  return String.intercalate "\n" <| lines.map fun line =>
    if line.endsWith ":" && line != "_lasso_scc:" then "Lveil_" ++ line
    else String.intercalate " " <| (line.splitOn " ").map fun token =>
      if labels.contains token then "Lveil_" ++ token else token

/-- All native inputs are embedded in the emitted C. Their contents participate
in the usual compiled-check cache key, even after editing an assembly routine. -/
private def sccAssembly (dir : System.FilePath) (isa : String) (apple : Bool) : IO String := do
  let engine ← IO.FS.readFile (dir / isa / "Engine.s")
  let callback ← IO.FS.readFile (dir / isa / "Callback.s")
  let entry := if apple then "_lasso_scc" else "lasso_scc"
  let header := ".text\n.balign 4\n.globl " ++ entry ++ "\n"
  let engine := if apple then engine.replace "lasso_scc:" "_lasso_scc:" else
      ".type lasso_scc,%function\n" ++ engine ++ ".size lasso_scc,lasso_edge-lasso_scc\n"
  let callback := if apple then
      (callback.splitOn ".section .note.GNU-stack").head!.replace "CALLBACK" "_veil_lasso_edge"
    else callback.replace "CALLBACK" "veil_lasso_edge"
  let body := header ++ (if apple then appleLabels (engine ++ callback) else engine ++ callback) ++
    "\n.text\n"
  return "__asm__(" ++ (toJson body).compress ++ ");\n"

private def nativeCode (folder : System.FilePath) (isTemporal : Bool) : IO String := do
  let tools := folder.parent.get!
  if !isTemporal then
    return "\n" ++ (← IO.FS.readFile (tools / "ModelChecker/Concrete/Assembly/Compiled/Bridge.c"))
  let dir := tools / "LivenessMC/Assembly/SCC"
  let bridge ← IO.FS.readFile (dir / "Compiled/Bridge.c")
  let recovery ← IO.FS.readFile (dir / "Recover.h")
  let mut code := "\n" ++ recovery ++ "\n" ++ bridge ++ "\n"
  for (arch, isa) in [("__x86_64__", "X64"), ("__aarch64__", "Arm64")] do
    code := code ++ "#if defined(" ++ arch ++ ")\n#ifdef __APPLE__\n" ++
      (← sccAssembly dir isa true) ++ "#else\n" ++ (← sccAssembly dir isa false) ++
      "#endif\n#endif\n"
  return code

/-- Declare the foreign symbol only in the temporary checker environment.
Ordinary compiled checks and client modules do not reference the bridge. -/
def run (mod : Module) (stx : Syntax) (labels : List String) (folder : System.FilePath)
    (numProperties : Option Nat) (mkCall : Ident → CommandElabM Term) : CommandElabM Unit := do
  if veil.assembly.proofOnly.get (← getOptions) then return
  let isTemporal := numProperties.isSome
  let support ← nativeCode folder isTemporal
  let (command, kind, progress) : String × TraceDisplay.ResultKind × ModelChecker.Concrete.ProgressDetails :=
    match numProperties with
    | none => ("model_check_assembly", .modelCheck, .modelCheck { allActionLabels := labels })
    | some n => ("temporal_check_assembly", .liveness, .liveness { numProperties := n })
  withoutModifyingEnv do
    let bridge := mkIdent (← liftCoreM <| mkFreshUserName `veilAssemblyBridge)
    let bridgeType := mkIdent (if isTemporal then `Veil.LivenessMC.Assembly.Bridge
                         else `Veil.ModelChecker.Concrete.Assembly.Bridge)
    if isTemporal then
      elabCommand (← `(command| @[extern "veil_lasso_search"] opaque $bridge : $bridgeType))
    else
      elabCommand (← `(command| @[extern "veil_lace_compiled"] opaque $bridge : $bridgeType))
    if (← get).messages.hasErrors then return
    let call ← mkCall bridge
    ExecutionWorkflow.run { name := command, actionLabels := labels, nativeSupport := support }
      kind mod stx .compiled call progress

end Veil.Assembly
