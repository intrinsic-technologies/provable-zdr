import ProvableZdr.Gate.Contracts.Launch.ClockRun
import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs

/-- A measured RET reads the continuation from the current stack and
preserves the task state and every general register other than RSP. -/
theorem gate_ret_frame {s : KernelState} {tid : Tid} {addr target : BitVec 64}
    (task : KernelData.UserExecution s.external tid) (i : StepInputs)
    (user : s.external.userExecution? tid = some task)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (code : CodeIn (codeRange addr [0xc3]) s)
    (low : addr.toNat < LinuxUserProofs.Memory.userLimit)
    (read : Readable s.external (stackPtr s) 8) (saved : memLoad s.external (stackPtr s) 64 = target)
    (userTarget : target.toNat < LinuxUserProofs.Memory.userLimit) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = target ∧
      u.external = s.external ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      stackPtr u = stackPtr s + 8 ∧ ∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  have free := refusal_of_codeAt s [0xc3] (by decide +kernel)
    (by rw [pc]; exact fun k hk => (code _ (mem_codeRange _ _ k hk)).2)
    (by rw [pc]; change addr.toNat + 1 ≤ _; omega)
  let a := attemptState s i.bits
  have pre := (forAllInputs_dataRetPre (s := a) (p := addr) pc).mpr
    ⟨read, by change (memLoad s.external (stackPtr s) 64).toNat < _; rwa [saved]⟩
  obtain ⟨u,ran,next,holds,frame⟩ := engineStep_of_stepExact s tid task i user ready
    (StepEffectAt.of_models (fun _ => ret_effect_step_data addr) i.tsc i.pageFaultPresent)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data addr) i.tsc i.pageFaultPresent)
    code pre free
  exact ⟨u,ran,holds.rip.trans saved,frame,next,holds.writes,
    fun r hr => holds.agrees.agree (.reg r) (by simpa using hr) rfl⟩

end ProvableZdr.Gate.Proof
