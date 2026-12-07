import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentAssembly
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentSimple
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentPid1
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExitGroup
import ProvableZdr.Gate.Proof.Machine.ChildCensus
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvBase

/-! # Every observed reply handler keeps the child's kill fields (`HandlerKill`)

The kernel side, by number (the case structure of `handler_pub`, `PubHandlers.lean`), with
`ResumeKillStep tid` from the source kernel: the scalar handlers (`simple_rk`, `clock_rk`,
`socket_rk`, `ioctl_rk`, `arch_rk`), the transfers (`io_rk`), PID 1's `fork` (`fork_rk`) and its `kill`
of a child that is not live (`kill_rk`), the child's `execve` (`execve_rk`) and `exit_group`
(`exit_group_rk`, which also gives the events). The events of every handler other than
`exit_group` come from `HandlerExitFree` (`KfSigkill.handlerExitFree`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

-- `HandlerExitFree` is defined in `EvBase.lean` (proved as `handlerExitFree`, `EvHandlers.lean`).

private theorem rkCatalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by
  decide

/-- Only PID 1 issues `fork` and `kill` (a copy of `parent_only`, `PubHandlers.lean`). -/
private theorem parent_only_rk {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) {n : Nat}
    (number : (Engine.syscallNumber call.entry.context).toNat = n) (barred : n = 57 ∨ n = 62) :
    t = pid1 := by
  refine Classical.byContradiction (fun child => ?_)
  have listed := mi.childCalls.pending_number child call
  rw [number] at listed
  rcases barred with rfl | rfl <;> exact absurd listed (by decide)

/-- `HandlerKill` at a reached source whose domain child is `tid`, present at the source. -/
theorem handlerKill_of (exitFree : HandlerExitFree) {h s w} {answers : List Answer} {tid : Tid}
    (inv : Invariant installed h s w) (mi : MachineInv s) (facts : Procs.Facts s.external (some tid))
    (big : 1 < tid.val) (present : (s.external.process? tid.toProcessId).isSome = true) :
    HandlerKill tid s answers := by
  intro t call r current pending ran notLive
  have census : (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
    by_cases parent : t = pid1
    · subst t
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨pc, member, registers⟩ := mi.pid1Ctx.pending found phase
      exact pid1_reply_census _ registers.1.allowed
    · exact child_reply_census _ (mi.childCalls.pending_number parent call)
  have lead : LeaderT tid s.external := fun t' hit => facts.leaders tid t' hit
  have old := ResumeKillStep.refl tid s.external
  by_cases group : (Engine.syscallNumber call.entry.context).toNat = 231
  · exact exit_group_rk inv mi facts call (BitVec.eq_of_toNat_eq group) ran
  refine ⟨?_, NoKillExit.of_noExits (exitFree call inv mi pending group ran)⟩
  rcases rkCatalog _ census with simple | io | ioctl | socket | fork | exec | kill | arch | clock | other
  · exact simple_rk old mi.sockets simple ran
  · exact io_rk lead old (MaskSteps.Rows.of_fields mi.masks)
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets
      (ChildCases.callerTargets mi call) io ran
  · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
    exact ioctl_rk old (ChildCases.ioctlSite mi call n) (n ▸ ran)
  · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
    exact socket_rk old (n ▸ ran)
  · have parent := parent_only_rk mi call fork (.inl rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq fork
    obtain ⟨selected, _, _⟩ := pendingSyscall_lookup call
    exact fork_rk mi old present selected (n ▸ ran)
  · exact execve_rk inv mi lead old call (BitVec.eq_of_toNat_eq exec) ran
  · have parent := parent_only_rk mi call kill (.inr rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
    exact (kill_rk inv mi facts big call kill (n ▸ ran) (fun hit => notLive ⟨rfl, kill, hit.1, hit.2⟩)).1
  · exact arch_rk mi old call (BitVec.eq_of_toNat_eq arch) ran
  · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
    exact clock_rk old (n ▸ ran)
  · exact (group other).elim

end ProvableZdr.Gate.Proof.KfSigkill
