import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentials
import LinuxUserProofs.VM.ArchPrctl
import LinuxUserProofs.VM.SetTidAddress

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

def StartupControl (entry : SyscallEntry) : Prop :=
  Engine.syscallNumber entry.context = SetTidAddress.number ∨
    Engine.syscallNumber entry.context = ArchPrctl.number ∧
      (Engine.syscallArguments entry.context).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS

/-- A returning handler may edit the calling task before the kernel installs
its user context. All other tasks still carry the original saved entries. -/
private theorem caller_return {h s u tid old edited entry value answers es events}
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (current : s.external.current = some tid) (found : s.external.task? tid = some old)
    (phase : edited.phase = Task.Phase.syscall entry) (debug : clear entry.context)
    (robust : edited.robustHead = 0) (owner : edited.process = old.process)
    (subset : edited.pendingSignals ⊆ old.pendingSignals) (unregistered : edited.rseq = none)
    (done_ : Engine.completeSyscall P s tid ⟨.returns value,s.external.setTask tid edited,events⟩ = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let k := s.external.setTask tid edited
  have editedAt : k.task? tid = some edited := by simp [k,task?_setTask]
  obtain ⟨ref,pending,taskEq,entryEq⟩ := pendingSyscall?_of (k := k) current editedAt phase
  let next := Engine.resumeSyscall {s with external := k} ref (Engine.returnFromSyscall ref.entry value)
  let active := {ref.task with phase := Task.Phase.user}
  have row : next.external.task? tid = some active := by simp [next,active,Engine.resumeSyscall,task?_setTask]
  change Engine.completeSyscall P s tid ⟨.returns value,k,events⟩ = _ at done_
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true] at done_
  -- lean-x86: a restart code is a gap on both sides of the clone-restart test.
  have gapIte : ∀ (c : Prop) {_ : Decidable c} (a b),
      (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
    intro c _ a b
    by_cases hc : c <;> simp [hc]
  split at done_
  case isTrue =>
    exfalso
    repeat' (first | contradiction | exact gapIte _ _ _ done_ | split at done_)
  simp only [pending] at done_
  change Engine.deliverSignals P next tid events = .next u es at done_
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have live : Files.DeliveryReady next.external := by
    refine ⟨ready.root,?_,ready.actions⟩
    change ((k.setTask tid active).task? pid1).map _ = _
    by_cases same : tid = pid1
    · subst tid
      simpa only [task?_setTask,ite_true,Option.map_some,active,taskEq,owner,found] using ready.init
    · simpa only [task?_setTask,ite_eq_right same,k] using ready.init
  have inactive (t : Task) (hit : next.external.task? tid = some t) : t.rseq = none := by
    cases Option.some.inj (row.symm.trans hit)
    simpa only [active,taskEq] using unregistered
  have editRow : Row s.external tid edited := by
    refine ⟨?_,robust,?_,?_,?_⟩
    · simp [Task.heldWait,phase]
    · simp [Task.exitWork,phase]
    · simp [phase]
    · simp [phase]
  have resources := (Resources.initial stop noStart).set tid found editRow owner subset
  have refRow : Row s.external tid ref.task := taskEq ▸ editRow
  have after : Resources s.external next.external :=
    resources.set tid editedAt (refRow.active .user (.inl rfl)) (by simp [taskEq]) (by simp [taskEq])
  have savedEdit : saved k := saved_set (saved_of_stop stop) tid edited (by simpa only [phase,savedClear] using debug)
  have initial : ScheduleState s.external next.external := ⟨after,saved_set savedEdit tid active True.intro⟩
  have final := initial.delivery live inactive done_
  have kept := ChildKept.default_delivery live done_
  have area := KernelFrame.delivery_storage live inactive done_
  have clear : Machine.debugPending u = false := by
    apply (delivery_debug live done_).trans
    change Machine.debugPending ((Engine.returnFromSyscall ref.entry value).installUser {s with external := k}) = false
    change SavedDebug.clear ref.entry.context
    rw [entryEq]
    exact debug
  apply final.resources.stop stop kept.exe (debug_of_saved final.saved (fun _ _ _ _ _ => clear))
  · intro id task e target savedEntry
    obtain ⟨before,atNext,frame⟩ := kept.tasks id task target
    have was := saved_entry frame savedEntry
    by_cases same : id = tid
    · subst id
      cases Option.some.inj (row.symm.trans atNext)
      cases was
    · have oldAt : s.external.task? id = some before := by
        simpa only [next,k,Engine.resumeSyscall,task?_setTask,ite_eq_right (Ne.symm same)] using atNext
      exact issued_next (stop.issue id before e oldAt was) _ ⟨_,oldAt,was⟩ ⟨_,target,savedEntry⟩
  · intro id old new e wait _ _ _ _ space _ _ args
    have disk := congrArg KernelData.fileSystem area.fields
    exact waitArgs_of_space (s := s) (congrArg (fun m => m.get? new.space) area.spaces |>.trans
      (show next.external.space? new.space = s.external.space? old.space by rw [space]; rfl))
      disk args

theorem tid_return_ordinary {k : KernelData} {tid task} (valid : k.tasksValid = true)
    (found : k.task? tid = some task) : Errno.restartCode? (BitVec.ofNat 64 tid.val) = none := by
  have bound : tid.val < pidMaxLimit := by
    simp only [KernelData.tasksValid,Bool.and_eq_true] at valid
    have row := List.all_eq_true.mp valid.2 (tid,task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at row
    exact row.1.1.1.1.1.1.2
  exact VM.restartCode?_tid (Nat.le_of_lt bound)

/-- The startup replies install a new TID address or FS base, preserving the
other tasks and the saved debug latches. A disallowed FS address returns EPERM. -/
theorem startup_control_step {h s u tid answers r es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (kind : StartupControl call.entry)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  have debug := saved_of_stop stop _ _ found
  rw [phase] at debug
  have robust := (stop.exitWork _ _ found).1
  rcases kind with nr | ⟨nr,option⟩
  · rw [nr,VM.setTidAddress_exact _ _ _ _ answers selected found mi.pid1.noKvm] at ran
    split at ran <;> cases ran
    exact caller_return (edited := {call.task with clearChildTid := (Engine.syscallArguments call.entry.context).arg1})
      stop mi noStart selected found phase debug robust rfl (fun _ mem => mem) (mi.childCalls.rseq tid call.task found) done_
  · rw [nr] at ran
    by_cases low : (Engine.syscallArguments call.entry.context).arg2.toNat < Memory.Range.taskSize
    · rw [VM.archPrctl_setFS_exact _ _ _ _ _ answers selected found phase option low mi.pid1.noKvm] at ran
      split at ran <;> cases ran
      let entry := VM.withFS call.entry (Engine.syscallArguments call.entry.context).arg2
      exact caller_return (edited := {call.task with phase := .syscall entry}) stop mi noStart selected
        found rfl debug robust rfl (fun _ mem => mem) (mi.childCalls.rseq tid call.task found) done_
    · have present : s.external.currentTask?.isSome = true := by simp [KernelData.currentTask?,selected,found]
      rw [VM.archPrctl_setFS_eperm_exact _ _ answers option (Nat.le_of_not_gt low) mi.pid1.noKvm present] at ran
      split at ran <;> cases ran
      exact return_step stop mi noStart call pending (value := Errno.EPERM.result) rfl rfl done_

/-- A setresuid or setresgid reply can replace the caller's credentials before
signal delivery. All existing blocked entries and their arguments survive. -/
theorem credentials_reply_step {h s u tid answers r es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (kind : Setresid.Kind)
    (ran : Syscalls.execute s.external (ChildTrack.setresNumber kind)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨v,out,change⟩ := ChildTrack.credentials_dispatch kind mi.pid1.noKvm call ran
  rcases change with unchanged | ⟨creds,changed⟩
  · exact return_step stop mi noStart call pending out unchanged done_
  · obtain ⟨_,kernel,events⟩ := r
    cases out
    cases changed
    obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
    have debug := saved_of_stop stop _ _ found
    rw [phase] at debug
    exact caller_return (edited := {call.task with credentials := creds}) stop mi noStart selected found
      phase debug (stop.exitWork _ _ found).1 rfl (fun _ mem => mem) (mi.childCalls.rseq tid call.task found) done_

end ProvableZdr.Gate.Proof.Extra.KernelStop
