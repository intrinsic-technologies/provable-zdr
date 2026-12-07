import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeRows
import ProvableZdr.Gate.Proof.Machine.ChildExecve

/-! # `PipeKept` for `execve`

An `execve` reads the path and the executable, queues its peers' exits (`Exit.beginThread`)
and completes (`Execve.complete`, which releases the close-on-exec descriptions): no pipe gains
a byte. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem retargetSignals_pipes (k : KernelData) (tid t mask) :
    (k.retargetSignals tid t mask).pipes = k.pipes := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => b.2.pipes)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]; rfl
      · simp only [ite_eq_right wake]; rfl

theorem beginThread_pipes (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus)
    (pf : Bool) : (Exit.beginThread k tid task status pf).pipes = k.pipes := by
  unfold Exit.beginThread
  simp only [Id.run]
  repeat' first | rfl | exact retargetSignals_pipes k tid _ _ | split

namespace ExecRows

local instance : Pre PipesSub := ⟨PipesSub.refl, fun ab bc => ab.trans bc⟩

private theorem of_exit {α : Type} {op : SysM α} (h : ∀ k, PipeExit.Rows.Keeps k op) : Walk.Act PipesSub op :=
  fun {ctx _ _} ran => h ctx.kernel (PipesSub.refl _) ran

local macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipesSub _ _); first
  | with_reducible exact PipesSub.refl _
  | (refine PipesSub.of_eq ?_; pipes_eq; done)))

/-- The peers' exits queued by an `execve` that waits for them. -/
local macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipesSub _ _); refine PipesSub.of_eq ?_; dsimp only; with_reducible refine foldl_pipes _ _ (fun _ x => ?_) _; obtain ⟨_, _⟩ := x; exact beginThread_pipes _ _ _ _ _))

theorem runStages (tid stages clear) : Walk.Act PipesSub (Exit.runStages tid stages clear) :=
  of_exit fun base => PipeExit.Rows.stages base tid stages clear
local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Exit.runStages"; exact Walk.From.of_act (runStages _ _ _)))

theorem execComplete (work) : Walk.Act PipesSub (Execve.complete work) :=
  of_exit fun base => PipeExit.Rows.execComplete base work
local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Execve.complete"; exact Walk.From.of_act (execComplete _)))

theorem exitFatal (pid status) : Walk.Act PipesSub (Exit.fatal pid status) := of_exit fun base => PipeExit.Rows.fatal base pid status
local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Exit.fatal"; exact Walk.From.of_act (exitFatal _ _)))

/-- `Execve.PeerOrderChoice.readFrom` (private) only reads answers (copy of `SocketReply.High`'s). -/
private theorem peerOrderFrom (peers : List Tid) (count : Nat) : ∀ ordered remaining permutes,
    LinuxLemmas.Execve.Reads ((privconst% LinuxUser.Syscalls.Execve
      LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom) peers count ordered remaining permutes) := by
  induction count with
  | zero =>
    intro ordered remaining permutes
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom))))
    exact LinuxLemmas.Execve.Reads.ret _
  | succ count ih =>
    intro ordered remaining permutes
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom))))
    refine LinuxLemmas.Execve.Reads.bind LinuxLemmas.Execve.Reads.answer (fun a => ?_)
    repeat' first
      | exact ih _ _ _
      | exact LinuxLemmas.Execve.Reads.stop _
      | split
      | dsimp only

private theorem fromReads {k : KernelData} {α : Type} {op : SysM α} (r : LinuxLemmas.Execve.Reads op) :
    Walk.From PipesSub k op :=
  fun prior ran => by rw [r ran]; exact prior

theorem runPeerSchedule (c p) : Walk.Act PipesSub
    ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.runPeerSchedule) c p) := by
  refine Walk.Act.of_from fun _ => ?_
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.runPeerSchedule))))
  repeat' first | with_reducible exact fromReads (peerOrderFrom _ _ _ _ _) | hwalk
local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Execve.runPeerSchedule"; exact Walk.From.of_act (runPeerSchedule _ _)))

theorem execFatal (f) : Walk.Act PipesSub
    ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) f) := by
  refine Walk.Act.of_from fun _ => ?_
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  repeat' hwalk
local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Execve.fatal"; exact Walk.From.of_act (execFatal _)))

theorem execRefuse (f) : Walk.Act PipesSub
    ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuse) f) := by
  refine Walk.Act.of_from fun _ => ?_
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.refuse))))
  repeat' hwalk
local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Execve.refuse"; exact Walk.From.of_act (execRefuse _)))

-- The path lookup and the argument copy of `execve` only read (`Execs.reads_openExecutable`,
-- `Execs.reads_input`).
local macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "ExceptT.run"; with_reducible exact pipeOfReads (ProvableZdr.Gate.Proof.Execs.reads_openExecutable _)))
local macro_rules | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "ExceptT.run"; with_reducible exact pipeOfReads (ProvableZdr.Gate.Proof.Execs.reads_input _ _ _ _)))

theorem currentTask (f : Task → Task) : Walk.Act PipesSub (modifyCurrentTask f) :=
  Walk.Act.of_from fun _ => by unfold modifyCurrentTask; repeat' hwalk

/-- The peers' exits queued by an `execve` that waits for them keep every pipe. -/
theorem prepare (peers : List (Tid × Task)) (caller item) : Walk.Act PipesSub (modifyKernel (fun k =>
    let changed := peers.foldl (fun k (tid, t) => Exit.beginThread k tid t (.exited 0) false) k
    { changed with pendingExecs := changed.pendingExecs.insert caller item })) := by
  have fold : ∀ (l : List (Tid × Task)) (k : KernelData),
      (l.foldl (fun k (tid, t) => Exit.beginThread k tid t (.exited 0) false) k).pipes = k.pipes := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons x xs ih =>
      intro k
      obtain ⟨tid, t⟩ := x
      rw [List.foldl_cons, ih]
      exact beginThread_pipes _ _ _ _ _
  rintro ctx _ _ ⟨⟩
  exact PipesSub.of_eq (fold _ _)

private theorem outRet (k : KernelData) (out : Outcome) :
    LinuxLemmas.Execve.Outcomes (PipesSub k) (fun _ => PipesSub k) (pure out) := by
  rintro ctx _ _ held ⟨⟩
  exact held

private theorem outAct {k : KernelData} {α : Type} {x : SysM α} {f : α → SysM Outcome}
    (one : Walk.Act PipesSub x) (next : ∀ a, LinuxLemmas.Execve.Outcomes (PipesSub k) (fun _ => PipesSub k) (f a)) :
    LinuxLemmas.Execve.Outcomes (PipesSub k) (fun _ => PipesSub k) (x >>= f) := by
  intro ctx last out held ran
  rw [StateT.run_bind] at ran
  cases first : x.run ctx with
  | error e => rw [first] at ran; cases ran
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    rw [first] at ran
    exact next a (held.trans (one first)) ran

private theorem outTail {k : KernelData} {op : SysM Outcome} (one : Walk.Act PipesSub op) :
    LinuxLemmas.Execve.Outcomes (PipesSub k) (fun _ => PipesSub k) op :=
  fun held ran => held.trans (one ran)

private theorem outRefuse (k : KernelData) (failure : Loader.Failure) :
    LinuxLemmas.Execve.Outcomes (PipesSub k) (fun _ => PipesSub k) (LinuxLemmas.Execve.refuse failure) := by
  intro ctx last out held ran
  cases failure <;> cases ran
  exact held

set_option maxHeartbeats 8000000 in
/-- The new `Execve.execute` (lean-x86) walked as in `SocketReply.High.execBody`: its reads
keep the kernel, its task writes, the peers' departure and their schedule keep every pipe, and
`complete` is `execComplete`. -/
theorem execveExecute raw : Walk.Act PipesSub (Execve.execute raw) := by
  have walk : ∀ k, LinuxLemmas.Execve.Outcomes (PipesSub k) (fun _ => PipesSub k) (Execve.execute raw) := by
    intro k
    unfold Execve.execute
    repeat' first
      | with_reducible exact outRet _ _
      | with_reducible apply LinuxLemmas.Execve.Outcomes.stop
      | with_reducible apply LinuxLemmas.Execve.Outcomes.stop_bind
      | with_reducible exact outTail (execComplete _)
      | execve_jp
      | execve_let
      | with_reducible exact outRefuse _ _
      | with_reducible refine outAct (currentTask _) (fun _ => ?_)
      | with_reducible refine outAct (prepare _ _ _) (fun _ => ?_)
      | with_reducible refine outAct (runPeerSchedule _ _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.task (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.current (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.peekError (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.pathAllocation (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.checkUserString ..) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.space (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.process (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.require ..) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.ret _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.reads_openExecutable _ _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.reads_input ..) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.discard (LinuxLemmas.Execve.Reads.requireThat ..)) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.readIfNext _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.interpreterOpenFailure (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.choice _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.yieldChoice (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.getContext _ (fun _ _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.branch _ _ _ (fun _ => ?_) (fun _ => ?_)
      | (try dsimp (config := { zeta := false }) only) <;> split
  intro ctx last v ran
  exact walk ctx.kernel (PipesSub.refl _) ran

end ExecRows

theorem pk_runStages (tid stages clear) : Walk.Act PipeKept (Exit.runStages tid stages clear) :=
  fun ran => (ExecRows.runStages tid stages clear ran).kept
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Exit.runStages"; exact Walk.From.of_act (pk_runStages _ _ _)))

theorem pk_execComplete (work) : Walk.Act PipeKept (Execve.complete work) :=
  fun ran => (ExecRows.execComplete work ran).kept
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Execve.complete"; exact Walk.From.of_act (pk_execComplete _)))

theorem pk_exitFatal (pid status) : Walk.Act PipeKept (Exit.fatal pid status) :=
  fun ran => (ExecRows.exitFatal pid status ran).kept
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Exit.fatal"; exact Walk.From.of_act (pk_exitFatal _ _)))

theorem pk_runPeerSchedule (c p) : Walk.Act PipeKept
    ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.runPeerSchedule) c p) :=
  fun ran => (ExecRows.runPeerSchedule c p ran).kept
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Execve.runPeerSchedule"; exact Walk.From.of_act (pk_runPeerSchedule _ _)))

theorem pk_execFatal (f) : Walk.Act PipeKept
    ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) f) :=
  fun ran => (ExecRows.execFatal f ran).kept
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Execve.fatal"; exact Walk.From.of_act (pk_execFatal _)))

theorem pk_execRefuse (f) : Walk.Act PipeKept
    ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuse) f) :=
  fun ran => (ExecRows.execRefuse f ran).kept
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Execve.refuse"; exact Walk.From.of_act (pk_execRefuse _)))

theorem pk_execveExecute raw : Walk.Act PipeKept (Execve.execute raw) :=
  fun ran => (ExecRows.execveExecute raw ran).kept

end ProvableZdr.Gate.Proof.Quiet.Handlers
