import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowRead
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowOpenClose

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

private theorem readCloseFd {nr : BitVec 64} {args : RawArguments}
    (ok : Llama2c.argsOk nr.toNat args = true) (number : nr = 0 ∨ nr = 19 ∨ nr = 3) :
    (args.arg1.setWidth 32).toNat ∈ [0,3,4] := by
  have small (h : Llama2c.fdIn args.arg1 [0,3,4] = true) : (args.arg1.setWidth 32).toNat ∈ [0,3,4] := by
    simp [Llama2c.fdIn] at h
    rcases h with h | h | h <;> rw [h] <;> decide
  rcases number with rfl | rfl | rfl
  · exact small ok
  · exact small (Bool.and_eq_true_iff.mp ok).1
  · change Llama2c.fdIn args.arg1 [3,4] = true at ok
    simp [Llama2c.fdIn] at ok
    rcases ok with h | h <;> rw [h] <;> decide

/-- An accepted non-output engine reply preserves the stdout queue and a reader. -/
theorem sinkRowFrame {k u : KernelState} {tid t e sink row answers events}
    (site : SinkCallSite k tid t e sink)
    (scalar : (Engine.syscallNumber e.context).toNat ≠ Llama2c.SYS_write)
    (vector : (Engine.syscallNumber e.context).toNat ≠ Llama2c.SYS_writev)
    (leave : (Engine.syscallNumber e.context).toNat ≠ Llama2c.SYS_exit_group)
    (held : SinkRow sink row k.external)
    (step : Engine.step P k (.reply answers) = .next u events) : SinkRow sink row u.external := by
  let nr := Engine.syscallNumber e.context
  let args := Engine.syscallArguments e.context
  have entry : PendingEntry k tid t e :=
    ⟨site.pending.current,site.pending.found,site.pending.phase,site.pending.filters⟩
  obtain ⟨r,exec,_⟩ := entry.accepted step
  have ran : Syscalls.execute k.external nr args answers (Engine.cpuInfo P) = .ok r := by
    simpa only [nr,args,VM.syscallNumber_eq] using exec
  obtain ⟨ref,pending,task,saved⟩ := pendingSyscall?_of site.pending.current site.pending.found site.pending.phase
  have finish : Engine.completeSyscall P k tid r = .next u events := by
    simpa only [Engine.step,site.pending.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
      ite_false,pending,Engine.replySyscall,Engine.seccompVerdict,task,site.pending.filters,saved,
      VM.syscallNumber_eq,exec] using step
  have h := SinkFrame.Held.of_site site.pending held
  have fds : SinkFrame.Descriptors k.external sink := SinkFrame.Descriptors.ofSite site
  have ok : Llama2c.argsOk nr.toNat args = true := site.call.args
  suffices framed : SinkFrame.Held tid sink row r.kernel ∧ NoRestore r.outcome from
    SinkFrame.complete framed.1 framed.2 finish
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloNumbers) ok with read | write | exit | opn | close | ioctl | arch | basic
  · exact SinkFrame.Reads.reply h @fds (readCloseFd ok (read.elim Or.inl (fun h => .inr (.inl h)))) read ran
  · rcases write with w | w
    · exact (scalar (congrArg BitVec.toNat w)).elim
    · exact (vector (congrArg BitVec.toNat w)).elim
  · exact (leave (congrArg BitVec.toNat exit)).elim
  · exact SinkFrame.openReply h (opn ▸ ran)
  · exact SinkFrame.closeReply h @fds (readCloseFd ok (.inr (.inr close))) (close ▸ ran)
  · exact SinkFrame.ioctl site h (ioctl ▸ ran)
  · exact SinkFrame.arch site h arch.1 ran
  · exact SinkFrame.basic h basic ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
