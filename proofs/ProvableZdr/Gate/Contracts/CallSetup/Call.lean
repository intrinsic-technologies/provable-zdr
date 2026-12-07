import ProvableZdr.Gate.Proof.Crypto.Operation
import LinuxUserProofs.Step.Models
import X86Proofs.Instructions.Call.Triple

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- The actual engine edge has the exact direct-CALL effect. In particular the stack
push is the only memory write; the effect's frame preserves the arguments and DF. -/
theorem call_effect {e : Edge} {im ret} (call : CryptoCall im e ret) {disp : BitVec 32}
    (target : (branchTarget e.before.RIP 5 (disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit)
    (ready : ∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent e.before)
    (code : CodeIn (codeRange e.before.RIP (encodeCallRel32 disp)) e.before)
    (push : ∀ i : StepInputs, ForAllInputs (DataPushPre e.before.RIP) (attemptState e.before i.bits)) :
    let eff := @callEffect KernelData (fun _ => branchTarget e.before.RIP 5 (disp.signExtend 64))
      (BitVec.add (n := 64) e.before.RIP 5) e.before
    eff.Holds e.before e.after ∧ e.after.external = (applyWrites e.before eff.writes).external := by
  obtain ⟨i, _, ordinary⟩ := call.run
  have step := ordinary.step
  obtain ⟨ref, atUser, _⟩ := ordinary
  obtain ⟨u, ran, _, holds, external⟩ := engineStep_of_stepExact_legacy0 e.before pid1 ref i
    atUser (ready i) [] 0xe8 (immBytes 32 disp) (by simp) (legacyOpcode_of_check _ (by decide))
    (by decide) (by simp [immBytes])
    (StepEffectAt.of_models (fun hl => call_rel32_effect_step_data e.before.RIP disp (hl ▸ target)) _ _)
    (StepExactAt.of_models (fun hl => call_rel32_effect_exact_data e.before.RIP disp (hl ▸ target)) _ _)
    code (push i)
  rw [step] at ran
  cases ran
  exact ⟨holds, external⟩

end ProvableZdr.Gate.Proof.CallSetup
