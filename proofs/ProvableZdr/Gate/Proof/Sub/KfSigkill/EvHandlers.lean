import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvKeep
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvScalar
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvRelease
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvDevices
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvConnect
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvExec
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv

/-! # No permitted handler but `exit_group` emits an exit (`handlerExitFree`)

The permitted numbers (`nrIn_of_mi`, `childReplyNumbers`), split as in the parent's
`handler_killAt` (`KillReply.lean`): each handler's lemma of the `Ev*.lean` files. Only PID 1 issues
`fork` and `kill` (`mi.childCalls.pending_number`). The site facts are the main proof's at the source:
`mi.pid1.noKvm`, `mi.sockets`, `mi.masks`, `mi.pid1.pid1Process` with `mi.defaultActions`,
`ChildCases.callerTargets`, `ChildCases.ioctlSite`, and those `kill_ev`, `arch_ev` and `execve_ev`
take from `inv` and `mi`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

private theorem evCatalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by
  decide

/-- Only PID 1 issues `fork` and `kill`. -/
private theorem evParentOnly {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) {n : Nat}
    (number : (Engine.syscallNumber call.entry.context).toNat = n) (barred : n = 57 ∨ n = 62) :
    t = pid1 := by
  refine Classical.byContradiction (fun child => ?_)
  have listed := mi.childCalls.pending_number child call
  rw [number] at listed
  rcases barred with rfl | rfl <;> exact absurd listed (by decide)

/-- The handlers of the first group of the catalog. -/
private theorem simple_ev {s : KernelState} {nr raw answers cpu r} (mi : MachineInv s)
    (member : nr.toNat ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318])
    (ran : Syscalls.execute s.external nr raw answers cpu = .ok r) : NoExits r.events := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show nr = 2 from BitVec.eq_of_toNat_eq h] at ran; exact open_ev ran
  · rw [show nr = 3 from BitVec.eq_of_toNat_eq h] at ran; exact close_ev ran
  · rw [show nr = 8 from BitVec.eq_of_toNat_eq h] at ran; exact lseek_ev ran
  · rw [show nr = 9 from BitVec.eq_of_toNat_eq h] at ran; exact mmap_ev ran
  · exact memory_ev (.inl (BitVec.eq_of_toNat_eq h)) ran
  · exact memory_ev (.inr (.inl (BitVec.eq_of_toNat_eq h))) ran
  · exact memory_ev (.inr (.inr (BitVec.eq_of_toNat_eq h))) ran
  · rw [show nr = 33 from BitVec.eq_of_toNat_eq h] at ran; exact dup2_ev ran
  · rw [show nr = 34 from BitVec.eq_of_toNat_eq h] at ran; exact pause_ev ran
  · rw [show nr = 42 from BitVec.eq_of_toNat_eq h] at ran; exact connect_ev mi.sockets ran
  · rw [show nr = 61 from BitVec.eq_of_toNat_eq h] at ran; exact wait_ev ran
  · exact credential_ev (.inl (BitVec.eq_of_toNat_eq h)) mi.pid1.noKvm ran
  · exact credential_ev (.inr (BitVec.eq_of_toNat_eq h)) mi.pid1.noKvm ran
  · rw [show nr = 218 from BitVec.eq_of_toNat_eq h] at ran; exact setTid_ev ran
  · rw [show nr = 230 from BitVec.eq_of_toNat_eq h] at ran; exact sleep_ev ran
  · rw [show nr = 293 from BitVec.eq_of_toNat_eq h] at ran; exact pipe_ev ran
  · rw [show nr = 302 from BitVec.eq_of_toNat_eq h] at ran; exact prlimit_ev ran
  · rw [show nr = 318 from BitVec.eq_of_toNat_eq h] at ran; exact random_ev ran

/-- No permitted handler except `exit_group` (231) emits an exit event. -/
theorem handlerExitFree : HandlerExitFree := by
  intro h s w answers t r call inv mi _ notExit ran
  rcases evCatalog _ (nrIn_of_mi mi call) with simple | io | ioctl | socket | fork | exec | kill | arch | clock | group
  · exact simple_ev mi simple ran
  · exact io_ev ⟨MaskSteps.Rows.of_fields mi.masks,
      Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩ mi.sockets
      (ChildCases.callerTargets mi call) io ran
  · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
    exact ioctl_ev (ChildCases.ioctlSite mi call n) (n ▸ ran)
  · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
    exact socket_ev (n ▸ ran)
  · have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq fork
    exact fork_ev (n ▸ ran)
  · exact execve_ev inv mi call (BitVec.eq_of_toNat_eq exec) ran
  · have parent := evParentOnly mi call kill (.inr rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
    exact kill_ev inv call kill (n ▸ ran)
  · exact arch_ev mi call (BitVec.eq_of_toNat_eq arch) ran
  · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
    exact clock_ev (n ▸ ran)
  · exact (notExit group).elim

end ProvableZdr.Gate.Proof.KfSigkill
