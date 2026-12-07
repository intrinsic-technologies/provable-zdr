import ProvableZdr.Gate.Contracts.Wire.Nonrun
import ProvableZdr.Gate.Contracts.Wire.AttestPayload
import ProvableZdr.Gate.Contracts.CallSetup.ReturnNotify

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem page_log (k : KernelData) (sid page) :
    ((k.copyFilePage sid page).getD k).drivers.nsmRequests = k.drivers.nsmRequests := by
  cases copy : k.copyFilePage sid page with
  | none => rfl
  | some next =>
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at copy
    obtain ⟨sp,_,⟨mapping,b⟩,_,eq⟩ := copy
    cases eq
    rfl

private theorem copy_log {k u : KernelData} {addr bytes}
    (copy : k.copyToUser addr bytes = some u) : u.drivers.nsmRequests = k.drivers.nsmRequests := by
  have go (sid) (page pages : Nat) (base : KernelData) :
      (KernelData.copyFilePages.go sid base page pages).drivers.nsmRequests = base.drivers.nsmRequests := by
    induction pages generalizing page base with
    | zero => rfl
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact (ih _ _).trans (page_log ..) | split
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨task,_,space,_,b,_,rfl⟩ := copy
  change (k.copyFilePages task.space addr bytes.length).drivers.nsmRequests = k.drivers.nsmRequests
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

private theorem field_logs {base : BitVec 64} {failure : Stop}
    (fields : List (BitVec 64 × BitVec 32)) {k after : KernelData}
    (ran : fields.foldlM (fun current (offset,value) => do
      let some next := current.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) | throw failure
      return next) k = (.ok after : Except Stop KernelData)) : after.drivers.nsmRequests = k.drivers.nsmRequests := by
  induction fields generalizing k with
  | nil => cases ran; rfl
  | cons field rest ih =>
    obtain ⟨offset,value⟩ := field
    rw [List.foldlM_cons] at ran
    cases copied : k.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) with
    | none => simp only [copied] at ran; cases ran
    | some next =>
      simp only [copied,pure_bind] at ran
      exact (ih ran).trans (copy_log copied)

private theorem refreshed {k after : KernelData} {tid} (ran : Rseq.refresh k tid = .ok after) :
    after.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold Rseq.refresh at ran
  split at ran <;> try (cases ran; rfl)
  split at ran
  · rename_i registration _
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    change (do
      let next ← (Rseq.idFields k.processor.id k.processor.id k.processor.node Rseq.singleCpuMmCid).foldlM
        (fun current (off,v) => do
          let some out := current.copyToUser (registration.address+off).toNat (littleEndianBytes v.toNat 4)
            | throw (.gap "rseq return-to-user access would force SIGSEGV or require a kernel page fault")
          return out) k
      return next.modifyTask tid fun t => {t with rseqNotify := false}) = (.ok after : Except Stop KernelData) at ran
    generalize h : (List.foldlM (m := Except Stop) _ k (Rseq.idFields k.processor.id k.processor.id k.processor.node Rseq.singleCpuMmCid) : Except Stop KernelData) = writes at ran
    cases writes with
    | error _ => contradiction
    | ok next =>
      cases ran
      change next.drivers.nsmRequests = k.drivers.nsmRequests
      exact field_logs (base := registration.address) _ h
  · split at ran <;> cases ran <;> rfl

/-- Linux can refresh a registered rseq area on return to PID 1. The four
user-memory writes and task-flag update preserve the submitted NSM log. -/
theorem ioctl_reply_return_context {s u : KernelState} {answers events value}
    {call : KernelData.PendingSyscall s.external pid1} {r : Syscalls.Result}
    (caller : s.external.pendingSyscall? pid1 = some call)
    (allow : Engine.seccompVerdict s.external call = .allow)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (ret : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (step : Engine.step P s (.reply answers) = .next u events) :
    (∃ c : KernelData.PendingSyscall r.kernel pid1, r.kernel.pendingSyscall? pid1 = some c ∧
      u.RIP = c.entry.returnPoint.rip ∧ events = r.events ∧ u.external.drivers.nsmRequests = r.kernel.drivers.nsmRequests) ∧
      (u.external.current = some pid1 → ∀ task, u.external.task? pid1 = some task →
        task.phase = .user → task.rseqNotify = false) := by
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
    ite_false,caller,Engine.replySyscall,allow,ran,Engine.completeSyscall,ret,Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  -- A restart code stops at a gap (the environment's for a clone restart, otherwise a feature gap),
  -- never at a successor.
  all_goals try (exfalso; revert step; (repeat' split) <;> simp; done)
  cases got : r.kernel.pendingSyscall? pid1 with
  | none => simp [got] at step
  | some c =>
    simp only [got] at step
    let v := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
    have found : v.external.task? pid1 = some {c.task with phase := .user} := by
      simp [v,Engine.resumeSyscall,task?_setTask]
    change Engine.deliverSignals P v pid1 r.events = .next u events at step
    refine ⟨?_,fun selected _ lookup phase => CallSetup.deliver_signals_notify_clear step selected lookup phase⟩
    refine ⟨c,rfl,?_⟩
    have flag : ({c.task with phase := .user} : Task).signalPending = false :=
      quiet c.task (Option.get_mem c.present)
    simp only [Engine.deliverSignals,found,flag,Bool.false_eq_true,ite_false] at step
    change Rseq.onUserReturn pid1 (.next v r.events) = .next u events at step
    simp only [Rseq.onUserReturn] at step
    cases refresh : Rseq.refreshIfNotified v.external pid1 with
    | error why => rw [refresh] at step; cases why <;> contradiction
    | ok after =>
      rw [refresh] at step
      cases step
      refine ⟨rfl,rfl,?_⟩
      change after.drivers.nsmRequests = v.external.drivers.nsmRequests
      unfold Rseq.refreshIfNotified at refresh
      split at refresh
      · exact refreshed refresh
      · cases refresh; rfl

theorem ioctl_reply_refresh {s u : KernelState} {answers events value}
    {call : KernelData.PendingSyscall s.external pid1} {r : Syscalls.Result}
    (caller : s.external.pendingSyscall? pid1 = some call)
    (allow : Engine.seccompVerdict s.external call = .allow)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (ret : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (step : Engine.step P s (.reply answers) = .next u events) :
    u.external.drivers.nsmRequests = r.kernel.drivers.nsmRequests ∧
      (u.external.current = some pid1 → ∀ task, u.external.task? pid1 = some task →
        task.phase = .user → task.rseqNotify = false) := by
  obtain ⟨⟨_,_,_,_,log⟩,notify⟩ := ioctl_reply_return_context caller allow ran ret quiet step
  exact ⟨log,notify⟩

end ProvableZdr.Gate.Contracts.Wire
