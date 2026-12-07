import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWrite
import ProvableZdr.Gate.Proof.Machine.ChildOpen

/-! # `PipeKept` for the census rows that may change the pipes

`read`/`readv` only consume, `close`/`dup2`/`connect`/`execve`/`exit_group` only release,
`kill` only signals, and `pipe2` adds an empty pipe: none adds a byte to a pipe. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem pk_pipeCreate a f : Walk.Act PipeKept (Pipe.create a f) :=
  Walk.Act.of_from fun _ => by unfold Pipe.create; repeat' hwalk

theorem pk_closeExecute a : Walk.Act PipeKept (Files.Close.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Close.execute; repeat' hwalk

/-- lean-x86: `dup2` is `DescriptorReplacement.execute`, whose walk times out; the run
analysis `Installs.dup2_run` (Machine/ChildInstall.lean) gives the kernel it ends with. -/
theorem pk_dup2Execute a : Walk.Act PipeKept (Files.Dup2.execute a) := by
  intro ctx last v ran
  rcases ProvableZdr.Gate.Proof.Installs.dup2_run a ran with
    same | ⟨_, _, _, _, _, _, same | ⟨_, _, released⟩⟩
  · rw [same]; exact PipeKept.refl _
  · rw [same]; exact PipeKept.same rfl
  · refine PipeKept.trans ?_ (PipeKept.releaseOpenFileChecked released)
    exact PipeKept.same rfl

theorem pk_exitGroupExecute s : Walk.Act PipeKept (ExitGroup.execute s) := by
  unfold ExitGroup.execute
  exact PipeExit.group_act s

/-! ## `kill` -/

open Lean Elab Tactic Meta in
/-- Fails unless the walk goal's operation is headed by a constant whose name ends in one of the
given suffixes. -/
elab "pipe_head" ps:(ppSpace str)+ : tactic => do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.getAppFn.isConstOf ``Walk.From do throwError "pipe_head: not a walk goal"
  let op := ty.appArg!.consumeMData
  let some n := op.getAppFn.constName? | throwError "pipe_head: no constant head"
  let s := n.toString
  unless ps.any (fun p => let p := p.getString; s == p || s.endsWith ("." ++ p)) do
    throwError "pipe_head: {n}"

/-! ## Steps that only read -/

/-- A step that only reads keeps every preorder. -/
theorem pipeOfReads {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {α : Type}
    {op : SysM α} (r : ProvableZdr.Gate.Proof.Walk.Reads op) : Walk.From R k op :=
  fun prior ran => by rw [r ran]; exact prior

theorem reads_checkIovecs (a : AddressSpace.Access) (bs : List Files.Iovec) (n : Nat) :
    ProvableZdr.Gate.Proof.Walk.Reads (Files.checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => simp only [Files.checkIovecsAccess]; exact ProvableZdr.Gate.Proof.Walk.Reads.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [Files.checkIovecsAccess]; exact ProvableZdr.Gate.Proof.Walk.Reads.ret _
    | succ n =>
      simp only [Files.checkIovecsAccess]
      exact ProvableZdr.Gate.Proof.Walk.Reads.bind (ProvableZdr.Gate.Proof.Walk.Reads.access _ _ _) fun _ => ih _

macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "importUserIovecs"; exact pipeOfReads (ProvableZdr.Gate.Proof.Walk.Reads.importIovecs _ _)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "checkIovecsAccess"; exact pipeOfReads (reads_checkIovecs _ _ _)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "checkUserAccess"; exact pipeOfReads (ProvableZdr.Gate.Proof.Walk.Reads.access _ _ _)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "readUserBytes"; exact pipeOfReads (ProvableZdr.Gate.Proof.Walk.Reads.readBytes _ _)))

/-- A copy-out made on a kernel the walk reached, followed by updates outside the pipes. -/
macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeKept _ _); refine PipeKept.trans (PipeKept.copyToUser (by with_reducible assumption)) ?_; refine PipeKept.same ?_; pipes_eq; done))

theorem wakeForSignal_pipes (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat) :
    (k.wakeForSignal pid t sig).1.pipes = k.pipes := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | split

theorem PipeKept.wakeModify {k w : KernelData} {pid : ProcessId} {t : Tid} {sig : Nat}
    {r : Option Tid} (h : k.wakeForSignal pid t sig = (w, r)) (p : ProcessId) (f : Process → Process) :
    PipeKept k (w.modifyProcess p f) := by
  refine PipeKept.same ?_
  have e := wakeForSignal_pipes k pid t sig
  rw [h] at e
  exact e

theorem PipeKept.wakeModifyFst (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat)
    (p : ProcessId) (f : Process → Process) :
    PipeKept k ((k.wakeForSignal pid t sig).1.modifyProcess p f) :=
  PipeKept.same (wakeForSignal_pipes k pid t sig)

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeKept _ _); exact PipeKept.wakeModify ‹_› _ _))
macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeKept _ _); exact PipeKept.wakeModifyFst _ _ _ _ _ _))

theorem pk_discardInitStop p s : Walk.Act PipeKept (SendSignal.discardInitStop p s) :=
  Walk.Act.of_from fun _ => by unfold SendSignal.discardInitStop; repeat' hwalk
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "SendSignal.discardInitStop"; exact Walk.From.of_act (pk_discardInitStop _ _)))

theorem pk_signalAction g s : Walk.Act PipeKept (SendSignal.action g s) :=
  Walk.Act.of_from fun _ => by unfold SendSignal.action; repeat' hwalk
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "SendSignal.action"; exact Walk.From.of_act (pk_signalAction _ _)))

theorem pk_signalIgnored k p b a s : Walk.Act PipeKept (SendSignal.ignored k p b a s) :=
  Walk.Act.of_from fun _ => by unfold SendSignal.ignored; repeat' hwalk
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "SendSignal.ignored"; exact Walk.From.of_act (pk_signalIgnored _ _ _ _ _)))

theorem pk_queueEntry a b c d e f : Walk.Act PipeKept (SendSignal.queueEntry a b c d e f) :=
  Walk.Act.of_from fun _ => by unfold SendSignal.queueEntry; repeat' hwalk
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "SendSignal.queueEntry"; exact Walk.From.of_act (pk_queueEntry _ _ _ _ _ _)))

theorem pk_killCaller p s : Walk.Act PipeKept (SendSignal.killCaller p s) := by
  unfold SendSignal.killCaller
  exact PipeExit.fatal_act p _
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "SendSignal.killCaller"; exact Walk.From.of_act (pk_killCaller _ _)))

theorem pk_killExecute raw : Walk.Act PipeKept (Kill.execute raw) :=
  Walk.Act.of_from fun _ => by unfold Kill.execute; repeat' hwalk

/-! ## `open` -/

theorem foldl_pipes {α : Type} (xs : List α) (f : KernelData → α → KernelData)
    (h : ∀ k x, (f k x).pipes = k.pipes) (k : KernelData) : (xs.foldl f k).pipes = k.pipes := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (h k x)

theorem fillHoles_pipes (s : KernelData) (file : FileId) (indices : List Nat) :
    (s.fillHoles file indices).pipes = s.pipes := by
  unfold KernelData.fillHoles
  refine foldl_pipes _ _ (fun t i => ?_) _
  dsimp only
  split
  · split
    · rfl
    · rfl
  · rfl

theorem syncFile_pipes (s : KernelData) (file : FileId) : (s.syncFile file).pipes = s.pipes := by
  unfold KernelData.syncFile
  dsimp only
  split
  · rfl
  · split
    · exact fillHoles_pipes _ _ _
    · exact fillHoles_pipes _ _ _

theorem truncateFileContents_pipes (k : KernelData) (file : FileId) (size : Nat) :
    (k.truncateFileContents file size).pipes = k.pipes := by
  unfold KernelData.truncateFileContents
  split
  · rfl
  · exact syncFile_pipes _ _

theorem truncateFile_pipes (k : KernelData) (file : FileId) (size : Nat) (c : Credentials) :
    (k.truncateFile file size c).pipes = k.pipes := by
  unfold KernelData.truncateFile
  split
  · rfl
  · exact truncateFileContents_pipes _ _ _

theorem openEffect_pipes (k : KernelData) (rs : Files.Open.Resources) (req : Files.Open.Request)
    (choice : Files.Open.Choice k rs req) : (Files.Open.effect k rs req choice).kernel.pipes = k.pipes := by
  cases choice with
  | openedExisting _ _ _ _ _ _ _ _ _ opening =>
    obtain ⟨rfl, _⟩ := Opens.opened_source opening
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · exact truncateFile_pipes _ _ _ _
    · rfl
  | created =>
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    pipes_eq
  | failed err why =>
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.kernelAfterFailure))))
    cases why with
    | createdAfterLookup =>
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
      pipes_eq
    | truncation _ _ _ _ _ _ _ _ _ st =>
      cases st
      · rfl
      · exact truncateFileContents_pipes _ _ _
    | _ => rfl

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeKept _ _); exact PipeKept.same (openEffect_pipes _ _ _ _)))

/-- lean-x86: the walk of `open` times out; the run analysis `Files.open_run_effect`
(Files/OpenExecution.lean) gives the kernel as the choice's effect. -/
theorem pk_openExecute a : Walk.Act PipeKept (Files.Open.execute a) := by
  intro ctx last v ran
  obtain ⟨_, choice, _, kernel, _⟩ :=
    ProvableZdr.Gate.Proof.Files.open_run_effect (request := a.toRequest) ran
  rw [kernel]
  exact PipeKept.same (openEffect_pipes _ _ _ choice)

end ProvableZdr.Gate.Proof.Quiet.Handlers
