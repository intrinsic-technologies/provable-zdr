import ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

open Lean.Parser.Tactic in
local macro "unfold_pipe " n:ident " at " hyp:locationHyp : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe
    (`LinuxUser.Syscalls.Pipe ++ n.getId))) at $hyp:locationHyp)

theorem held_pipe_run {c : Context} {file opened id}
    (openedAt : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id) :
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file).run c = .ok ((opened,id),c) := by
    change ((do let some f := (← get).kernel.openFiles.openFiles.get? file | throw Stop.heldOpenFileMissing
                match f.target.testPipe with
                | .is p => pure (f,p)
                | .isNot | .unknown => throw (.invariant "the open description a blocked pipe call waits on is not a pipe")) :
                SysM (OpenFile × PipeId)).run c = _
    simp only [StateT.run_bind, StateT.run_get, pure_bind, openedAt, target, OpenTarget.testPipe, StateT.run_pure]
    rfl

theorem pipe_lookup_run {c : Context} {id pipe} (live : c.kernel.pipe? id = some pipe) :
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id).run c = .ok (pipe,c) := by
    change ((do
      let some p := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
      pure p) :
      SysM LinuxUser.Pipe).run c = _
    simp [StateT.run_bind, StateT.run_get, pure_bind, live, StateT.run_pure]
    rfl

theorem except_ok_bind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl

/-- One pass of the pipe read (`readPass`) either reads, blocks, or observes EOF. A
nonblocking description never reaches the wait (the caller checks it first). Under the retained
pipe facts, an error can only come from the reply's count or the copy. -/
theorem pipe_read_pass_error {c : Context} {file opened id pipe tid t entry sp bs n first why}
    (pages : WriterPages c.kernel) (growth : c.failedGrowths ≠ none) (live : c.kernel.pipe? id = some pipe)
    (blocking : pipe.isEmpty = true → c.kernel.pipeHasWriter id = true →
      opened.hasFlag Files.OpenFlags.O_NONBLOCK = false)
    (cur : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (space : c.kernel.currentSpace? = some sp) (parent : t.space = ⟨0⟩) (saved : t.phase = .syscall entry)
    (err : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id bs n first).run c =
      .error why) : ReadStop c.kernel c why := by
  unfold_pipe readPass at err
  have atPipe := pipe_lookup_run live
  rw [StateT.run_bind, atPipe, except_ok_bind] at err
  dsimp only at err
  cases empty : pipe.isEmpty with
  | true =>
    simp only [empty,ite_true] at err
    cases writers : c.kernel.pipeHasWriter id with
    | false =>
      simp [StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, writers, pure, StateT.pure,
        Except.bind, Except.pure] at err
    | true =>
      have nonblock := blocking empty writers
      simp [StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, writers, pure, StateT.pure,
        Except.bind, Except.pure, nonblock, block, getSyscallEntry, getCurrentTask, row, saved, modifyCurrentTask,
        getCurrent, cur, setKernel, modifyKernel, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at err
  | false =>
    simp only [empty,Bool.false_eq_true,ite_false] at err
    refine StopsOnly.of_bind (WriteStep.countStep c.kernel) (fun copied =>
      StopsOnly.of_bind (WriteStep.discardStep (WriteStep.scatter pages row parent space bs (pipe.peek n) copied))
        (fun _ => StopsOnly.of_bind (WriteStep.ofCountStep c.kernel _ _) (fun choice =>
          StopsOnly.of_noError fun d stop bad => ?_))) c why rfl growth err
    obtain ⟨_,_⟩ := choice
    dsimp only at bad
    unfold_pipe setPipe at bad
    unfold_pipe notifyWriters at bad
    unfold_pipe notifyReaders at bad
    simp [modifyKernel, setKernel, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, Except.pure, StateT.run] at bad
    all_goals (repeat' split at bad) <;> cases bad

/-- A normal pipe retry either reads, blocks, or observes EOF. Under the
retained file and pipe facts, an error can only come from its copy. -/
theorem pipe_read_error {c : Context} {file opened id pipe tid t entry sp bs n why}
    (pages : WriterPages c.kernel) (growth : c.failedGrowths ≠ none)
    (openedAt : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some pipe) (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false)
    (cur : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (space : c.kernel.currentSpace? = some sp) (parent : t.space = ⟨0⟩) (saved : t.phase = .syscall entry)
    (err : (Pipe.resumeRead file bs n).run c = .error why) : ReadStop c.kernel c why := by
  have grab := held_pipe_run openedAt target
  unfold Pipe.resumeRead at err
  rw [StateT.run_bind, grab, except_ok_bind] at err
  exact pipe_read_pass_error pages growth live (fun _ _ => blocking) cur row space parent saved err

/-- The scalar and vector retries share the buffer list passed to the pipe. -/
inductive PipeReadWait (file : OpenFileId) : Wait → List UserBuffer → Nat → Prop where
  | scalar (b : BitVec 64) (n : Nat) : PipeReadWait file (.pipeRead file b n) [⟨b.toNat,n⟩] n
  | vector (bs : List UserBuffer) (n : Nat) : PipeReadWait file (.pipeReadv file bs n) bs n

private theorem pipe_read_source {h s task entry wait file bs n} (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (kind : PipeReadWait file wait bs n) :
    ∃ opened id pipe, s.external.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id ∧
      s.external.pipe? id = some pipe ∧ opened.hasFlag Files.OpenFlags.O_NONBLOCK = false := by
  obtain ⟨_, facts⟩ := mi.procs
  have valid := (privconst% ProvableZdr.Gate.Proof.MachineProcsSleep ProvableZdr.Gate.Proof.Procs.blocked_valid)
    facts.tasks found blocked
  have has : (s.external.openFiles.openFiles.get? file).any (fun f => f.target.testPipe matches .is _) = true := by
    cases kind with
    | scalar => exact valid
    | vector => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).1
  obtain ⟨opened, atFile, isPipe⟩ := (Option.any_eq_true _ _).mp has
  obtain ⟨id, target⟩ : ∃ id, opened.target = .pipe id := by
    cases tag : opened.target <;> simp [tag, OpenTarget.testPipe] at isPipe <;> exact ⟨_,rfl⟩
  have live := field.files file opened atFile
  rw [target] at live
  obtain ⟨pipe, atPipe⟩ := Option.isSome_iff_exists.mp live
  have held := field.held _ _ _ found (show task.heldWait = some wait by simp [Task.heldWait,blocked])
  have ref : file ∈ wait.references := by cases kind <;> simp [Wait.references]
  obtain ⟨f, lookup, flags⟩ := held file ref
  cases Option.some.inj (atFile.symm.trans lookup)
  exact ⟨opened,id,pipe,atFile,target,atPipe,flags id target⟩

private theorem growth_space {k u : KernelData} (grows : KernelFrame.Grows k u) {sid}
    (present : (k.space? sid).isSome = true) : (u.space? sid).isSome = true := by
  apply grows.induct_state (A := fun v => (v.space? sid).isSome = true) present
  intro v id start n m _ old
  unfold StackGrowth.grow
  split
  · exact old
  · change ((KernelData.modifySpace _ _ _).spaces[sid]?).isSome = true
    simp only [KernelData.modifySpace, KernelData.mapFreshPages, Std.TreeMap.getElem?_modify]
    split
    · rename_i eq
      obtain rfl := Std.LawfulEqCmp.eq_of_compare eq
      rw [ite_eq_left eq]
      simp only [Option.isSome_map]
      change v.spaces[id]?.isSome = true
      exact old
    · exact old

def pipeCaller (k : KernelData) (task : Task) (entry : SyscallEntry) : KernelData :=
  {k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}

theorem pipe_read_inputs {h s cursor task entry wait file bs n k} (inv : Invariant installed h s cursor)
    (mi : MachineInv s) (field : KernelStop h s) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry wait) (kind : PipeReadWait file wait bs n)
    (grows : KernelFrame.Grows s.external k) :
    let active := pipeCaller k task entry
    ∃ opened id pipe sp, active.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id ∧
      active.pipe? id = some pipe ∧ opened.hasFlag Files.OpenFlags.O_NONBLOCK = false ∧
      active.currentTask? = some {task with phase := .syscall entry} ∧ active.currentSpace? = some sp ∧
      task.space = ⟨0⟩ ∧ WriterPages active ∧ active.openFiles = s.external.openFiles ∧ active.drivers.kvm = s.external.drivers.kvm := by
  let caller := {task with phase := .syscall entry}
  let active := pipeCaller k task entry
  obtain ⟨opened,id,pipe,atFile,target,atPipe,flags⟩ := pipe_read_source mi field found blocked kind
  have tables := grows.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) fun v i a l m _ old =>
    old.trans (Contracts.Attempt.sameTables_grow v i a l m.permissions m.kind)
  have pipes : k.pipes = s.external.pipes := grows.induct_state (A := fun v => v.pipes = s.external.pipes) rfl (by
    intro v i a l m _ old
    unfold StackGrowth.grow
    split <;> exact old)
  have parent := inv.endpoint.refined.machine.images.taskSpace _ found
  obtain ⟨_,_,_,sp,_,initial,_⟩ := inv.endpoint.refined.machine.images.source
  obtain ⟨now,atSpace⟩ := Option.isSome_iff_exists.mp (growth_space grows (Option.isSome_of_eq_some initial))
  have currentTask : active.currentTask? = some caller := by
    change active.task? pid1 = some caller
    simp [active,pipeCaller,caller,task?_setTask]
  have space : active.currentSpace? = some now := by
    unfold KernelData.currentSpace?
    rw [currentTask]
    change k.space? task.space = some now
    rw [parent]; exact atSpace
  have pages := WriteStep.pages_after_growth inv grows
  have activePages : WriterPages active := ⟨pages.anonymous,fun _ _ _ _ _ _ _ _ no => no⟩
  exact ⟨opened,id,pipe,now,
    (show active.openFiles.openFiles.get? file = some opened from by change k.openFiles.openFiles.get? file = _; rw [tables.openFiles,atFile]),
    target,(show active.pipe? id = some pipe from by change k.pipes.get? id = _; rw [pipes]; exact atPipe),
    flags,currentTask,space,parent,activePages,tables.openFiles,tables.kvm⟩

/-- A scalar or vectored PID-1 pipe read that fails inside the syscall is a quiet
stop. A reported growth retains its upper mapping and consumes an answer. -/
theorem pipe_read_stop_of_field {h s cursor task entry wait file bs n k why} (inv : Invariant installed h s cursor)
    (mi : MachineInv s) (field : KernelStop h s) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry wait) (kind : PipeReadWait file wait bs n)
    (grows : KernelFrame.Grows s.external k) (packet : List Answer) :
    let caller := {task with phase := .syscall entry}
    let active := {k with current := some pid1}.setTask pid1 caller
    let c : Context := ⟨active,packet,[],some [],Engine.cpuInfo P⟩
    (Pipe.resumeRead file bs n).run c = .error why → ReadStop k c why := by
  dsimp only
  intro err
  let caller := {task with phase := .syscall entry}
  let active := pipeCaller k task entry
  let c : Context := ⟨active,packet,[],some [],Engine.cpuInfo P⟩
  obtain ⟨opened,id,pipe,sp,atFile,target,atPipe,flags,currentTask,space,parent,pages,_,_⟩ :=
    pipe_read_inputs inv mi field found blocked kind grows
  have stopped := pipe_read_error (c := c) pages (by simp [c]) atFile target atPipe flags rfl
    currentTask space parent (show caller.phase = .syscall entry from rfl) err
  exact ⟨⟨stopped.quiet,stopped.upper⟩,stopped.packet⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
