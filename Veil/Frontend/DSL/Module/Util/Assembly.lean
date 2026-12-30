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
  let task := System.FilePath.mk dir / (decl.toString ++ if isTemporal then "-interned" else "")
  let args := #["-B", (folder / "workspace.py").toString, ← getFileName, decl.toString,
    "--out", task.toString] ++ (if isTemporal then #["--temporal"] else #[])
  try
    let result ← IO.Process.output { cmd := "python3", args }
    if result.exitCode == 0 then return result.stdout.trimAscii.toString
    logWarning m!"Could not prepare assembly workspace {task}. {result.stderr.trimAscii.toString}"
  catch e =>
    logWarning m!"Could not prepare assembly workspace {task}. {e.toMessageData}"
  return manual

/-- All native inputs are embedded in the emitted C. Their contents participate
in the usual compiled-check cache key, even after editing an assembly routine. -/
private def nativeCode (folder : System.FilePath) (isTemporal : Bool) : IO String := do
  let tools := folder.parent.get!
  if !isTemporal then
    return "\n" ++ (← IO.FS.readFile (tools / "ModelChecker/Concrete/Assembly/Compiled/Bridge.c"))
  let emitter := tools / "LivenessMC/Assembly/Interned/Compiled/emit.py"
  let result ← IO.Process.output { cmd := "python3", args := #["-B", emitter.toString] }
  if result.exitCode != 0 then
    throw <| IO.userError s!"Could not embed the Lasso assembly checker. {result.stderr.trimAscii}"
  return result.stdout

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
    let bridgeType := mkIdent (if isTemporal then `Veil.LivenessMC.Assembly.Invoke
                         else `Veil.ModelChecker.Concrete.Assembly.Bridge)
    if isTemporal then
      elabCommand (← `(command| @[extern "veil_lasso_interned"] opaque $bridge : $bridgeType))
    else
      elabCommand (← `(command| @[extern "veil_lace_compiled"] opaque $bridge : $bridgeType))
    if (← get).messages.hasErrors then return
    let call ← mkCall bridge
    ExecutionWorkflow.run { name := command, actionLabels := labels, nativeSupport := support }
      kind mod stx .compiled call progress

end Veil.Assembly
