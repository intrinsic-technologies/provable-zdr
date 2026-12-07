import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubSimple
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubKill
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubFork
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubExec

/-! # `Rows` through every permitted reply handler except `exit_group`

The case structure of `MaskSteps.reply` (`Machine/Fields/MasksReply.lean`). `exit_group` (231) is
excluded: with no `.yield` answer, `Exit.group` runs the caller's notify stage inline, and a lone
child's `finishProcess` publishes its group's status in the handler. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Frame.Publication

private theorem pubCatalog : ∀ n ∈ processHandlerNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by
  decide

/-- Only PID 1 issues `fork` and `kill`. -/
private theorem parent_only {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) {n : Nat}
    (number : (Engine.syscallNumber call.entry.context).toNat = n) (barred : n = 57 ∨ n = 62) :
    t = pid1 := by
  refine Classical.byContradiction (fun child => ?_)
  have listed := mi.childCalls.pending_number child call
  rw [number] at listed
  rcases barred with rfl | rfl <;> exact absurd listed (by decide)

theorem handler_pub {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t) (pending : s.external.pendingSyscall? t = some call)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈ processHandlerNumbers)
    (notExit : (Engine.syscallNumber call.entry.context).toNat ≠ 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Rows s.external r.kernel := by
  have old := Rows.initial mi
  rcases pubCatalog _ listed with simple | io | ioctl | socket | fork | exec | kill | arch | clock | group
  · exact simple_pub old mi.sockets simple ran
  · exact io_pub old (MaskSteps.Rows.of_fields mi.masks)
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets
      (ChildCases.callerTargets mi call) io ran
  · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
    exact ioctl_pub old (ChildCases.ioctlSite mi call n) (n ▸ ran)
  · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
    exact socket_pub old (n ▸ ran)
  · have parent := parent_only mi call fork (.inl rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq fork
    obtain ⟨selected, _, _⟩ := pendingSyscall_lookup call
    exact fork_pub mi old selected (n ▸ ran)
  · exact execve_pub inv mi old call (BitVec.eq_of_toNat_eq exec) ran
  · have parent := parent_only mi call kill (.inr rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
    exact kill_pub inv old call kill (n ▸ ran)
  · exact arch_pub mi old call (BitVec.eq_of_toNat_eq arch) ran
  · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
    exact clock_pub old (n ▸ ran)
  · exact (notExit group).elim

end ProvableZdr.Gate.Proof.KfSigkill
