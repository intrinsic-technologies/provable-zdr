import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentials
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

/-- Install the very entry saved by the child's syscall, for any returned value.
The signal scan may leave the caller in group exit. -/
theorem thread_child_return {base s u tid r es val} (old : ThreadRows base s tid)
    (before : KernelData.PendingSyscall s.external tid) (returned : r.outcome = .returns val)
    (entry : ∀ caller : KernelData.PendingSyscall r.kernel tid, caller.entry = before.entry)
    (ready : Files.DeliveryReady r.kernel) (unregistered : ∀ t, r.kernel.task? tid = some t → t.rseq = none)
    (ran : Engine.completeSyscall P s tid r = .next u es) : ThreadRows base u tid := by
  obtain ⟨c,delivery⟩ := returning_delivery returned ran
  obtain ⟨_,hit,phase⟩ := pendingSyscall_lookup before
  have row := old.stored _ hit
  rw [phase] at row
  obtain ⟨_,found,pending⟩ := pendingSyscall_lookup c
  have stored : StoredRows base tid r.kernel := by
    intro task lookup
    cases Option.some.inj (found.symm.trans lookup)
    rw [pending,entry c]
    exact row
  exact old.returned stored ready unregistered returned ran

theorem PathState.child_return_frame {s u tid p j answers r es val} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (returned : r.outcome = .returns val)
    (entry : ∀ caller : KernelData.PendingSyscall r.kernel tid, caller.entry = call.entry)
    (mem : ParentFileMemory s.external r.kernel) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelPath s u tid := by
  cases found : u.external.task? tid with
  | none => exact .absent found
  | some t =>
    let frame := ParentFileMemory.complete mi call pending ran done_ mem
    have initial := ThreadRows.source old held (TaskAt.lookup call.toTaskAt)
    obtain ⟨⟨_,ready,_⟩,_⟩ := KernelFrame.handlerKept mi pending ran
    have rows := thread_child_return initial call returned entry ready (handler_unregistered mi call ran tid) done_
    exact ThreadRows.targetWithOrigin rows (old.storage.fileFrame mi.peerPages.2 other frame)
      (fun _ _ _ => frame.task_read mi.peerPages.2 other old.storage.memory old.storage.regions old.storage.isolated found _)

theorem PathState.child_return {s u tid p j answers r es val} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (returned : r.outcome = .returns val)
    (entry : ∀ caller : KernelData.PendingSyscall r.kernel tid, caller.entry = call.entry)
    (mem : ParentFileMemory s.external r.kernel) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    PathState u tid :=
  (old.child_return_frame mi other held call pending ran returned entry mem done_).toPathState

private theorem same_entry {k u : KernelData} {tid} (old : KernelData.PendingSyscall k tid)
    (new : KernelData.PendingSyscall u tid) (same : (u.task? tid).map Task.phase = (k.task? tid).map Task.phase) :
    new.entry = old.entry := by
  obtain ⟨_,left,a⟩ := pendingSyscall_lookup new
  obtain ⟨_,right,b⟩ := pendingSyscall_lookup old
  simpa only [right,left,Option.map_some,a,b,Option.some.injEq,Task.Phase.syscall.injEq] using same

/-- Dup2 and both credential handlers return with the child's original saved
entry, including on an errno return. -/
theorem PathState.child_admin_frame {s u tid p j answers r es} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (numbers : (Engine.syscallNumber call.entry.context).toNat ∈ [33,117,119])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelPath s u tid := by
  obtain ⟨memory,pages⟩ := SameMemory.handler mi call
    ((by decide : ∀ n ∈ ([33,117,119] : List Nat), n ∈ ([3,33,34,41,117,119] : List Nat)) _ numbers) ran
  let frame : ParentFileMemory s.external r.kernel := .of_parent (.of_same pages memory)
  have credentials (kind : Syscalls.Setresid.Kind) (num : Engine.syscallNumber call.entry.context = setresNumber kind) :
      KernelPath s u tid := by
    obtain ⟨v,returned,effect⟩ := credentials_dispatch kind mi.pid1.noKvm call (num ▸ ran)
    apply old.child_return_frame mi other held call pending ran returned _ frame done_
    intro caller
    apply same_entry call caller
    rcases effect with eq | ⟨creds,eq⟩
    · rw [eq]
    · simp only [eq,task?_setTask,ite_true,(pendingSyscall_lookup call).2.1,Option.map_some]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at numbers
  rcases numbers with n|n|n
  · obtain ⟨dup,v,returned⟩ := Files.dup2_dispatch mi.sockets ((BitVec.eq_of_toNat_eq (y := 33#64) n) ▸ ran)
    exact old.child_return_frame mi other held call pending ran returned (fun caller => same_entry call caller
      (by simp only [KernelData.task?,dup.tasks])) frame done_
  · exact credentials .user (BitVec.eq_of_toNat_eq n)
  · exact credentials .group (BitVec.eq_of_toNat_eq n)

theorem PathState.child_admin {s u tid p j answers r es} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (numbers : (Engine.syscallNumber call.entry.context).toNat ∈ [33,117,119])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : PathState u tid :=
  (old.child_admin_frame mi other held call pending numbers ran done_).toPathState

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
