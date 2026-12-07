import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkRun

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Signal queue updates leave these task fields intact on a returning child. -/
structure ReturnTask where
  phase : Task.Phase
  process : ProcessId
  space : AddressSpaceId
  files : FileTableId
  fs : FsContextId
  rseqNotify : Bool

def returnTask (t : Task) : ReturnTask := ⟨t.phase,t.process,t.space,t.fileTable,t.fsContext,t.rseqNotify⟩

structure ReturnFrame (k u : KernelData) : Prop where
  rows : ∀ id, (u.task? id).map returnTask = (k.task? id).map returnTask
  current : u.current = k.current
  spaces : u.spaces = k.spaces
  backing : u.backing = k.backing
  fileTables : u.fileTables = k.fileTables
  openFiles : u.openFiles = k.openFiles
  fsContexts : u.fsContexts = k.fsContexts

namespace ReturnFrame
theorem refl (k : KernelData) : ReturnFrame k k := ⟨fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem trans {k m u} (a : ReturnFrame k m) (b : ReturnFrame m u) : ReturnFrame k u :=
  ⟨fun t => (b.rows t).trans (a.rows t),b.current.trans a.current,b.spaces.trans a.spaces,
    b.backing.trans a.backing,b.fileTables.trans a.fileTables,b.openFiles.trans a.openFiles,b.fsContexts.trans a.fsContexts⟩

theorem modifyTask (k : KernelData) (id : Tid) (f : Task → Task) (same : ∀ t, returnTask (f t) = returnTask t) :
    ReturnFrame k (k.modifyTask id f) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro q
  rw [task?_modifyTask]
  split
  · subst q; simp only [Option.map_map,Function.comp_def,same]
  · rfl

theorem dequeue {k tid t} (found : k.task? tid = some t) (info : Signal.Info) :
    ReturnFrame k (Files.dequeueSignal k tid t info) := by
  let mid := if t.pendingSignals.contains info then k.setTask tid {t with pendingSignals := t.pendingSignals.erase info}
    else k.modifyProcess t.process fun p => {p with sharedPending := p.sharedPending.erase info}
  have first : ReturnFrame k mid := by
    unfold mid
    split
    · refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
      intro q
      rw [task?_setTask]
      split
      · subst q; rw [found]; rfl
      · rfl
    · exact ⟨fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact first.trans (modifyTask mid tid (fun task => {task with sharedSignalWake :=
    !(task.unblockedSignals (mid.sharedPending task)).isEmpty}) (fun _ => rfl))

theorem row {k u tid t} (f : ReturnFrame k u) (old : k.task? tid = some t) :
    ∃ t', u.task? tid = some t' ∧ returnTask t' = returnTask t := by
  exact Option.map_eq_some_iff.mp ((f.rows tid).trans (by rw [old]; rfl))

theorem leaders {k u : KernelData} (f : ReturnFrame k u) (old : Procs.TaskLeaders k) : Procs.TaskLeaders u := by
  intro id t found
  obtain ⟨v,was,eq⟩ := Option.map_eq_some_iff.mp ((f.rows id).symm.trans (by rw [found]; rfl))
  exact (congrArg ReturnTask.process eq).symm.trans (old id v was)
end ReturnFrame

def ExitingAfterSignal (k : KernelData) (tid : Tid) : Prop :=
  ∃ t w, k.task? tid = some t ∧ t.phase = .exiting w ∧ t.rseqNotify = false

/-- A live task is the only member of its group. Staging the group's
exit puts this task in cleanup, including when an instruction trapped. -/
theorem exiting_group_member {k : KernelData} {tid t} (proc : Process) (status : ExitStatus)
    (leaders : Procs.TaskLeaders k) (found : k.task? tid = some t)
    (phase : t.phase = .user ∨ ∃ fault, t.phase = .trapped fault) :
    ExitingAfterSignal (VM.startGroupExitMembers k t.process proc status (k.threadsInOrder t.process)) tid := by
  have members := Procs.ExitGroupCall.members leaders found
  let filtered := {k with pendingExecs := k.pendingExecs.filter fun id _ => !(k.task? id).any (fun (v : Task) => v.process == t.process)}
  let val := proc.groupExit.getD status
  let marked := filtered.modifyProcess t.process (fun g => {g with groupExit := some val})
  have noWake := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone)
    (k := marked) (task := t) (t := tid) (member := t) (show marked.threadsInOrder t.process = _ from members)
    (~~~t.blockedSignals)
  rw [members]
  change ExitingAfterSignal {Syscalls.Exit.beginThread marked tid t val false with current := none} tid
  let work : Task.ExitWork := ⟨val,.cleanup,none,t.heldWait,false⟩
  let update := fun task : Task => Rseq.clear {task with phase := .exiting work,pendingSignals := []}
  have atMarked : marked.task? tid = some t := found
  have changed : (marked.modifyTask tid update).task? tid = some (update t) := by
    simp [task?_modifyTask,atMarked]
  unfold Syscalls.Exit.beginThread
  rcases phase with user | ⟨fault,trapped⟩
  · simp only [Id.run,Task.exitWork,user,Option.isSome_none,Bool.false_eq_true,ite_false,noWake]
    split <;> exact ⟨update t,work,changed,rfl,rfl⟩
  · simp only [Id.run,Task.exitWork,trapped,Option.isSome_none,Bool.false_eq_true,ite_false,noWake]
    split <;> exact ⟨update t,work,changed,rfl,rfl⟩

/-- The selected gate task is its group's only thread. A fatal delivery
therefore stages that very task for exit in the group's single-member fold. -/
private theorem fatal_child {s u : KernelState} {tid t status es out} (ready : Files.DeliveryReady s.external)
    (leaders : Procs.TaskLeaders s.external) (found : s.external.task? tid = some t) (user : t.phase = .user)
    (run : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s t.process status es false = .next u out) :
    ExitingAfterSignal u.external tid := by
  obtain ⟨proc,_,_,done_⟩ := KernelFrame.fatal_group ready run
  rw [done_]
  exact exiting_group_member proc status leaders found (.inl user)

/-- A default-disposition delivery either returns to the same machine
context and task resources or stages the selected child for exit. -/
def SignalReturn (s u : KernelState) (tid : Tid) (es out : List Event) : Prop :=
  (ReturnFrame s.external u.external ∧ Machine.ThreadContext.capture u = Machine.ThreadContext.capture s ∧ out = es) ∨
  ExitingAfterSignal u.external tid

private theorem finish_wake {s u : KernelState} {tid es out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
        s.external.modifyTask tid (fun t => {t with sharedSignalWake := false}) else s.external}
      es none = .next u out) : SignalReturn s u tid es out := by
  rw [Files.finish_signal_eq] at ran
  cases ran
  left
  refine ⟨?_,rfl,rfl⟩
  split
  · exact ReturnFrame.modifyTask _ _ _ (fun _ => rfl)
  · exact .refl _

private theorem signal_scan (fuel : Nat) {s u : KernelState} {tid task es out}
    (ready : Files.DeliveryReady s.external) (leaders : Procs.TaskLeaders s.external)
    (found : s.external.task? tid = some task) (user : task.phase = .user)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es none = .next u out) :
    SignalReturn s u tid es out := by
  induction fuel generalizing s task with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finish_wake ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake ran
    rename_i active atTask
    cases Option.some.inj (found.symm.trans atTask)
    split at ran <;> try exact finish_wake ran
    rename_i info picked
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external tid task info
    have frame : ReturnFrame s.external k := ReturnFrame.dequeue found info
    have next := (Files.dequeue_signal_frame (info := info) ready found).2
    obtain ⟨t,hit,same⟩ := frame.row found
    have phase : t.phase = .user := (congrArg ReturnTask.phase same).trans user
    have group : t.process = task.process := congrArg ReturnTask.process same
    have retry (run : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es none = .next u out) :
        SignalReturn s u tid es out := by
      rcases ih next (frame.leaders leaders) hit phase run with ⟨rest,ctx,events⟩ | dead
      · exact .inl ⟨frame.trans rest,ctx,events⟩
      · exact .inr dead
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have dfl : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with dfl | ign
        · exact dfl
        · simp [Signal.Action.ignores,ign] at notIgnored
      simp only [dfl,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran
      · exact retry ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact .inr (fatal_child (s := {s with external := k}) next (frame.leaders leaders) hit phase (by rw [group]; exact ran))

/-- Covers both accepted outcomes, including fatal delivery when SIGKILL
is queued between syscall issue and reply. On a continuing path the rseq
notification remains clear; fatal exit clears it when staging the task. -/
theorem signal_return {s u : KernelState} {tid task es out}
    (ready : Files.DeliveryReady s.external) (leaders : Procs.TaskLeaders s.external)
    (found : s.external.task? tid = some task) (user : task.phase = .user) (refresh : task.rseqNotify = false)
    (ran : Engine.deliverSignals P s tid es = .next u out) : SignalReturn s u tid es out := by
  have finish {v events} (scan : SignalReturn s v tid es events)
      (ret : Rseq.onUserReturn tid (.next v events) = .next u out) : SignalReturn s u tid es out := by
    have calm : (v.external.task? tid).all (fun t => !t.rseqNotify) := by
      rcases scan with ⟨frame,_,_⟩ | ⟨t,w,atTask,_,noRefresh⟩
      · obtain ⟨t,hit,same⟩ := frame.row found
        have flag : t.rseqNotify = false := (congrArg ReturnTask.rseqNotify same).trans refresh
        simp only [hit,Option.all_some,flag,Bool.not_false]
      · simp only [atTask,Option.all_some,noRefresh,Bool.not_false]
    rw [VM.onUserReturn_quiet events calm] at ret
    cases ret
    exact scan
  unfold Engine.deliverSignals at ran
  simp only [found] at ran
  split at ran
  · generalize outcome : Engine.deliverSignalsUpTo P _ s tid es none _ = result at ran
    cases result with
    | next v events => exact finish (signal_scan _ ready leaders found user outcome) ran
    | _ => cases ran
  · rw [Files.finish_signal_eq] at ran
    exact finish (.inl ⟨.refl _,rfl,rfl⟩) ran

end ProvableZdr.Gate.Proof.Extra.ChildTrack
