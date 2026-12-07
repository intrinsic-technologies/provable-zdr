import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillWalk
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubDeliver

/-! # `KillKeep` through syscall completion

`completeSyscall_killKeep` takes `KillAt base t` at the handler's kernel to `KillKeep base · t` after the
completion: a return sets the caller's phase to `.user` (a task update that keeps every signal
view) and delivers (`deliver_killKeep`), an exec start delivers, a block keeps every signal
view, and an exit changes nothing. Delivery's premises at the handler's kernel are
`Files.DeliveryReady`, `Procs.TaskLeaders` and `SigkillDfl`; `KillUnblocked` is `KillAt.unblocked`.

`completeSyscall_exits_kill`: the `.exits` completion requires the caller to be absent or exiting,
so for the caller `t` every kernel keeps it (`KillKeep.of_exiting`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

theorem killDefault_at {k : KernelData} (dfl : SigkillDfl k) (t : Tid) : KillDefault k t :=
  fun p hit => dfl _ p hit

theorem completeSyscall_killKeep {base : KernelData} {s u : KernelState} {c t : Tid} {r : Syscalls.Result} {es}
    (m : KillAt base t r.kernel) (ready : Files.DeliveryReady r.kernel) (leaders : Procs.TaskLeaders r.kernel)
    (dfl : SigkillDfl r.kernel) (noRestore : ∀ x f, r.outcome ≠ .restores x f)
    (completed : Engine.completeSyscall P s c r = .next u es) : KillKeep base u.external t := by
  cases out : r.outcome with
  | returns v =>
    obtain ⟨call, _, _, dead, delivery⟩ := completeSyscall_return_delivery out completed
    have hit : r.kernel.task? c = some call.task := Option.eq_some_of_isSome call.present
    have m' : KillAt base t (r.kernel.setTask c {call.task with phase := .user}) :=
      m.set hit _ (by unfold taskSignalView; rw [dead]; rfl)
    have ready' : Files.DeliveryReady (r.kernel.setTask c {call.task with phase := .user}) := by
      refine ⟨ready.root, ?_, ready.actions⟩
      change ((r.kernel.setTask c {call.task with phase := .user}).task? pid1).map _ = _
      rw [LinuxUserProofs.task?_setTask]
      split
      · rename_i eq
        subst eq
        have old := ready.init
        rw [hit] at old
        exact old
      · exact ready.init
    have leaders' : Procs.TaskLeaders (r.kernel.setTask c {call.task with phase := .user}) := by
      intro id task got
      rw [LinuxUserProofs.task?_setTask] at got
      split at got
      · rename_i eq
        subst eq
        cases got
        exact leaders _ call.task hit
      · exact leaders id task got
    exact m'.keep.trans (deliver_killKeep ready' leaders' m'.unblocked (killDefault_at dfl t) delivery)
  | executes e sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at completed
    split at completed <;> try contradiction
    split at completed <;> try contradiction
    split at completed <;> try contradiction
    exact m.keep.trans (deliver_killKeep ready leaders m.unblocked (killDefault_at dfl t) completed)
  | restores x f => exact absurd out (noRestore x f)
  | blocked =>
    obtain ⟨pv, tv⟩ := completeSyscall_blocked_signalView out completed
    have procs : u.external.processes = r.kernel.processes := congrArg Prod.fst pv
    have frame : SetterFrame r.kernel u.external :=
      ⟨tv, fun q => by simp only [KernelData.process?, procs]⟩
    exact m.keep.trans (KillKeep.of_setter frame)
  | exits =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    cases completed
    exact m.keep

/-- An `.exits` completion of `t`'s own call leaves `t` absent or exiting. -/
theorem completeSyscall_exits_kill {k : KernelData} {s u : KernelState} {t : Tid} {r : Syscalls.Result} {es}
    (out : r.outcome = .exits) (completed : Engine.completeSyscall P s t r = .next u es) :
    KillKeep k u.external t := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
  repeat' (first | contradiction | split at completed)
  rename_i guard
  cases completed
  refine KillKeep.of_exiting (fun task found live => ?_)
  simp only [Bool.or_eq_true, not_or] at guard
  apply guard.1
  rw [found]
  simp [live]

end ProvableZdr.Gate.Proof.KfSigkill
