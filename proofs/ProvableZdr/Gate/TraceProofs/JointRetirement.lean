import ProvableZdr.Gate.TraceProofs.SoloFatal
import ProvableZdr.Gate.TraceProofs.ResourceRelease

/-! The child’s last thread retires while another process remains alive. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

-- The VM exit proof uses the same private suboperation of the pinned model.
local macro "childReparent" : term => do
  let privateName := Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0
  return Lean.mkIdent (["LinuxUser","Syscalls","Exit","reparent"].foldl Lean.Name.str privateName)

/-- Once this group's last thread is removed, unrelated tasks may remain in the
kernel. A non-init process with no children reaches publication without a reparent
packet. Every packet is passed through. -/
private theorem retirement_body {k : KernelData} {tid : Tid} {t w proc}
    (current : k.current = some tid) (found : k.task? tid = some t)
    (stage : w.stage = .notify) (ordinary : t.process ≠ .namespaceInit)
    (noChildren : (retireExitTask k tid t.process).childrenOf tid = [])
    (noSiblings : (retireExitTask k tid t.process).tasks.toList.any (fun p => p.2.process == t.process) = false)
    (group : (retireExitTask k tid t.process).process? t.process = some proc)
    (committed : proc.groupExit.getD w.status = w.status)
    (answers : List Answer) (cpu : CpuInfo) :
    let retired := retireExitTask k tid t.process
    (Exit.advance w).run ⟨k,answers,[],some [],cpu⟩ =
      match retired.finishProcess t.process w.status w.status with
      | .error why => .error (.gap why)
      | .ok (next,log) => .ok (.exits,⟨next,answers,log,some [],cpu⟩) := by
  intro retired
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  have reparent : (childReparent retired tid t).run ctx = .ok (retired,ctx) := by
    conv => lhs; unfold StateT.run; arg 0; whnf
    simp [ordinary,show retired.childrenOf tid = [] from noChildren,pure,StateT.pure,Except.pure]
  have caller : k.currentTask? = some t := by simp [KernelData.currentTask?,current,found]
  simp only [Exit.advance,getCurrent,getCurrentTask,current,caller,stage,
    StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure]
  dsimp only [retired,retireExitTask,ctx] at reparent
  rw [reparent]
  change (Except.bind _ _) = _
  simp only [bind,Except.bind]
  dsimp only [retireExitTask] at noSiblings group
  rw [noSiblings]
  simp only [Bool.false_eq_true,ite_false]
  have free : t.process.requireNotGlobalInit retired.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,ordinary]
  change (StateT.bind (liftRequire (t.process.requireNotGlobalInit retired.hostFacts.nestedPidNamespace)) _).run _ = _
  simp only [free,liftRequire, StateT.bind, StateT.run,pure,StateT.pure,bind,Except.pure,Except.bind,group,
    committed,ite_self]
  cases published : retired.finishProcess t.process w.status w.status with
  | error why => dsimp only [retired,retireExitTask] at published; rw [published]; rfl
  | ok result => obtain ⟨next,log⟩ := result; dsimp only [retired,retireExitTask] at published; rw [published]; rfl

private theorem queued_prepare {k u : KernelData} {pid : ProcessId}
    (queued : k.prepareParentNotification pid = .ok (u,true)) : u = k := by
  unfold KernelData.prepareParentNotification at queued
  simp only [pure,Except.pure] at queued
  repeat' split at queued
  all_goals first | contradiction | (cases queued <;> rfl)

/-- Publishing the group's committed wait status either emits the exit immediately,
or preserves it in the queued child process for the idle SIGCHLD reply. -/
theorem finish_process_exit {k u : KernelData} {pid : ProcessId} {proc status reported log}
    (found : k.process? pid = some proc)
    (published : k.finishProcess pid status reported = .ok (u,log)) :
    log = [.exit pid status] ∨
      (log = [] ∧ u.notifyingChild = some pid ∧ ∃ p, u.process? pid = some p ∧ p.exitStatus = some status) := by
  let marked := k.modifyProcess pid fun p => {p with groupExit := some status,leaderExitStatus := some reported}
  unfold KernelData.finishProcess at published
  simp only [bind,Except.bind,pure,Except.pure] at published
  split at published
  · contradiction
  · rename_i pair prepared
    obtain ⟨ready,wait⟩ := pair
    cases wait
    · cases published; exact .inl rfl
    · cases published
      have same : ready = marked := queued_prepare prepared
      subst ready
      refine .inr ⟨rfl,rfl,⟨{proc with groupExit := some status,leaderExitStatus := some reported},?_,rfl⟩⟩
      change (k.modifyProcess pid _).process? pid = _
      simp [KernelData.process?,KernelData.modifyProcess,
        show k.processes[pid]? = some proc from found]

/-- Facts about the child after removing its last thread. Its parent and other
unrelated tasks may still be present. -/
structure LastChildThread (k : KernelData) (tid : Tid) (t : Task) (status : ExitStatus) : Prop where
  identity : t.process = tid.toProcessId
  ordinary : t.process ≠ .namespaceInit
  children : (retireExitTask k tid t.process).childrenOf tid = []
  siblings : (retireExitTask k tid t.process).tasks.toList.any (fun p => p.2.process == t.process) = false
  committed : ∃ proc, (retireExitTask k tid t.process).process? t.process = some proc ∧ proc.groupExit.getD status = status

private abbrev parentAndStatus (p : LinuxUser.Process) := (p.parentThread,p.groupExit)

private theorem modify_keeps_parent_status (k : KernelData) (pid q : ProcessId)
    (g : LinuxUser.Process → LinuxUser.Process) (keep : ∀ proc, parentAndStatus (g proc) = parentAndStatus proc) :
    ((k.modifyProcess pid g).process? q).map parentAndStatus = (k.process? q).map parentAndStatus := by
  simp only [KernelData.modifyProcess,KernelData.process?, Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify]
  split
  · rename_i equal
    have same : pid = q := by
      cases pid; cases q
      simp only [compare,instOrdProcessId.ord,Ordering.then_eq_eq,and_true] at equal
      exact congrArg ProcessId.mk ((compareOfLessAndEq_eq_eq Nat.le_refl Nat.not_le).mp equal)
    simp [same,Option.map_map,Function.comp_def,keep]
  · rfl

private theorem retire_parent_status (k : KernelData) (tid : Tid) (pid q : ProcessId) :
    ((retireExitTask k tid pid).process? q).map parentAndStatus = (k.process? q).map parentAndStatus := by
  let observe (s : KernelData) := (s.process? q).map parentAndStatus
  have signal : observe (k.retireSignalTarget pid tid) = observe k := by
    unfold KernelData.retireSignalTarget
    split
    · rfl
    · exact modify_keeps_parent_status _ _ _ _ (fun _ => rfl)
  have leader (s : KernelData) : observe (s.rememberLeader pid) = observe s := by
    unfold KernelData.rememberLeader
    split <;> first | rfl | exact modify_keeps_parent_status _ _ _ _ (fun _ => rfl)
  unfold retireExitTask
  split
  · exact (leader _).trans signal
  · exact signal

/-- Establish the notification facts from ordinary pre-retirement lookups.
Retiring a leader may record credentials and change a signal target, while its
parent and committed group exit stay fixed. -/
theorem LastChildThread.of_private_group {k : KernelData} {tid : Tid} {t : Task} {proc status}
    (identity : t.process = tid.toProcessId) (ordinary : t.process ≠ .namespaceInit)
    (found : k.process? t.process = some proc) (committed : proc.groupExit.getD status = status)
    (childless : ∀ pid p, k.process? pid = some p → p.parentThread ≠ some tid)
    (single : ∀ id task, k.task? id = some task → task.process = t.process → id = tid) :
    LastChildThread k tid t status := by
  let retired := retireExitTask k tid t.process
  have view (q) : (retired.process? q).map parentAndStatus = (k.process? q).map parentAndStatus :=
    retire_parent_status k tid t.process q
  refine ⟨identity,ordinary,?_,?_,?_⟩
  · change retired.childrenOf tid = []
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro id member
    obtain ⟨⟨pid,child⟩,item,isChild⟩ := List.mem_filterMap.mp member
    have childEntry : retired.process? pid = some child := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp item
    have same := view pid
    rw [childEntry] at same
    cases old : k.process? pid with
    | none => simp [old] at same
    | some p =>
      have parents := congrArg Prod.fst (Option.some.inj (by simpa [old] using same : some (parentAndStatus child) = some (parentAndStatus p)))
      have other : child.parentThread ≠ some tid := fun h => childless pid p old (parents.symm.trans h)
      simp [other] at isChild
  · apply List.any_eq_false.mpr
    rintro ⟨id,task⟩ m
    have item : (k.tasks.erase tid).get? id = some task := by
      rw [← (retire_task_fields k tid t.process).2]
      exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp m
    by_cases same : tid = id
    · subst id; simp at item
    · have old : k.task? id = some task := by
        simpa [KernelData.task?,Std.TreeMap.getElem?_erase,same,Ne.symm same] using item
      exact fun group => same (single id task old (beq_iff_eq.mp group)).symm
  · have same := view t.process
    rw [found] at same
    cases h : retired.process? t.process with
    | none => simp [h] at same
    | some p =>
      have statusEq := congrArg Prod.snd (Option.some.inj (by simpa [h] using same : some (parentAndStatus p) = some (parentAndStatus proc)))
      exact ⟨p,rfl,(congrArg (·.getD status) statusEq).trans committed⟩

/-- An accepted last-thread notification reply consumes no answers. It preserves
every pipe and either emits the child's committed status or leaves that exact
status for an idle parent-notification reply. -/
theorem retirement_reply_frame {p : Machine.Platform} {j u : KernelState} {tid : Tid} {t w answers log}
    (current : j.external.current = some tid) (found : j.external.task? tid = some t)
    (phase : t.phase = .exiting w) (stage : w.stage = .notify) (last : LastChildThread j.external tid t w.status)
    (step : Engine.step p j (.reply answers) = .next u log) :
    answers = [] ∧ u.external.pipes = j.external.pipes ∧
      (log = [.exit tid.toProcessId w.status] ∨
        (log = [] ∧ u.external.notifyingChild = some tid.toProcessId ∧
          ∃ proc, u.external.process? tid.toProcessId = some proc ∧ proc.exitStatus = some w.status)) := by
  let retired := retireExitTask j.external tid t.process
  obtain ⟨proc,group,committed⟩ := last.committed
  have body := retirement_body current found stage last.ordinary last.children last.siblings group committed answers (Engine.cpuInfo p)
  obtain ⟨ref, atTask, same⟩ := taskAt?_of_task? found
  have noPending : j.external.pendingSyscall? tid = none := by
    simp [KernelData.pendingSyscall?,atTask,same,phase,Task.Phase.syscallEntry?]
  dsimp only at body
  change (Exit.advance w).run _ = (match retired.finishProcess t.process w.status w.status with
    | .error why => .error (.gap why)
    | .ok (next,events) => .ok (.exits,⟨next,answers,events,some [],Engine.cpuInfo p⟩)) at body
  cases published : retired.finishProcess t.process w.status w.status with
  | error why =>
    rw [published] at body
    have wrapped := growingStacks_run_error _ ⟨j.external,answers,[],none,Engine.cpuInfo p⟩ _ body
      (fun _ _ _ _ => nofun)
    have stop : runOutcome j.external answers (advanceExit w) (Engine.cpuInfo p) = .error (.gap why) := by
      simp only [runOutcome,advanceExit,wrapped,bind,Except.bind]
    simp [Engine.step,current,noPending,found,phase,stop,Step.Result.ofStop] at step
  | ok pair =>
    obtain ⟨next,events⟩ := pair
    rw [published] at body
    have wrapped := growingStacks_run_ok _ ⟨j.external,answers,[],none,Engine.cpuInfo p⟩ _ _ body
    cases answers with
    | cons a rest =>
      have stop : runOutcome j.external (a :: rest) (advanceExit w) (Engine.cpuInfo p) = .error (.input .extra) := by
        simp only [runOutcome,advanceExit,wrapped,bind,Except.bind]
        rfl
      simp [Engine.step,current,noPending,found,phase,stop,Step.Result.ofStop] at step
    | nil =>
      have result : runOutcome j.external [] (advanceExit w) (Engine.cpuInfo p) = .ok ⟨.exits,next,events⟩ := by
        simp only [runOutcome,advanceExit,wrapped,bind,Except.bind]
        rfl
      have publication := finish_process_exit (k := retired) group published
      rw [last.identity] at publication
      have pipes := (finish_process_pipes published).trans (retire_task_fields j.external tid t.process).1
      simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
        noPending,found,Option.map_some,phase,result, Engine.completeSyscall,Rseq.guardTransition] at step
      repeat' split at step
      all_goals first | contradiction | (obtain ⟨rfl,rfl⟩ := Step.Result.next.inj step; exact ⟨rfl,pipes,publication⟩)

/-- The last thread's retirement is valid bookkeeping after an inline solo exit,
including kernels that publish SIGCHLD in a second, idle reply. -/
theorem align_retirement {j u : KernelState} {tid : Tid} {t w left right answers log prior soloEvents jointTail soloTail}
    (current : j.external.current = some tid) (found : j.external.task? tid = some t)
    (phase : t.phase = .exiting w) (stage : w.stage = .notify) (last : LastChildThread j.external tid t w.status)
    (step : Engine.step P j (.reply answers) = .next u log)
    (already : Event.exit tid.toProcessId w.status ∈ soloEvents)
    (rest : ReplayAlignment tid left right (prior ++ log) soloEvents jointTail soloTail) :
    ReplayAlignment tid left right prior soloEvents (⟨j,.reply answers,u,log⟩ :: jointTail) soloTail := by
  obtain ⟨rfl,pipes,event⟩ := retirement_reply_frame current found phase stage last step
  apply ReplayAlignment.jointExit _ rest
  refine ⟨w.status,?_,already,?_,by simp [Llama2c.pipeBytes,KernelData.pipe?,pipes]⟩
  · change (do
      if j.external.current == some tid then return (← (← j.external.task? tid).exitWork).status
      guard (j.external.current.isNone && j.external.notifyingChild == some tid.toProcessId)
      let p ← j.external.process? tid.toProcessId
      p.exitStatus <|> p.groupExit <|> p.leaderExitStatus) = some w.status
    simp [current,found,Task.exitWork,phase]
  · rcases event with rfl | ⟨rfl,_,_⟩ <;> simp

end ProvableZdr.Gate.FrameProofs
