import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Contracts.Coverage.MachineFields

/-! # The resume case of `Frame.sigkillProvenance`: PID 1 never blocks in `kill`

KernelStop's `ParentWaitArgs` names the call of every blocked PID 1 wait; none is `kill` (62). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

theorem noBlockedKill_of_stop {h : List Edge} {s : KernelState} (stop : Extra.KernelStop h s)
    (ctx : Coverage.Pid1Ctx s) :
    ∀ t e w, s.external.task? pid1 = some t → t.phase = .blocked e w →
      (Engine.syscallNumber e.context).toNat ≠ 62 := by
  intro t e w found phase bad
  by_cases isSend : ∃ it, w = .socket (.vsock (.send it))
  · obtain ⟨it, rfl⟩ := isSend
    have one := ctx.blocked_send_number found phase
    omega
  have args := stop.pid1WaitArgs found phase
  have nr : Engine.syscallNumber e.context = 62 := BitVec.eq_of_toNat_eq bad
  cases w <;> simp_all [Extra.KernelStop.ParentWaitArgs]
  all_goals repeat' first | split at args | contradiction | simp_all

end ProvableZdr.Gate.Proof.KfSigkill
