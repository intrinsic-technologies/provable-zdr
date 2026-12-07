import ProvableZdr.Gate.Proof.Crypto.Deployment.Segments
import ProvableZdr.Gate.Proof.SoloAtCall
import LinuxUserProofs.Step.Models
import LinuxUserProofs.Lift.Eval
import X86Proofs.Instructions.Call.Triple

namespace ProvableZdr.Gate.Proof.Crypto

open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge LinuxUser.Loader
open X86 X86.UserProcess X86Proofs CryptoBridge

theorem _root_.ProvableZdr.Gate.Proof.CryptoCall.selectedBefore {im e ret} (call : CryptoCall im e ret) :
    Control.selected e.before :=
  CallSetup.active call

/-- All release CALLs push into the measured gate stack. The source of the reply seal
is inside a helper with its own 32-byte frame. -/
theorem _root_.ProvableZdr.Gate.Proof.CryptoCall.callerStack {im e ret} (call : CryptoCall im e ret)
    (frame : Control.DispatcherFrame e.before) :
    (stackPtr e.before).toNat = Control.phaseSP ∨ (stackPtr e.before).toNat = Control.phaseSP - 32 := by
  have ctx := Control.activeContext call.selectedBefore.1 call.selectedBefore.2
  have census : ∀ x ∈ ReleasePC.cryptoCalls, x.1 = 0x40659f ∨ (0x4011b1 ≤ x.1 ∧ x.1 ≤ 0x4057e4) := by decide +kernel
  rcases census _ call.call with reply | main
  · right
    exact (frame.replySeal _ ctx (by
      apply BitVec.toNat_inj.mp
      exact reply)).1
  · left
    exact frame.stack _ ctx (.inl main)

/-- The real external CALL reaches a ready LinuxUser state. It pushes precisely its
return address onto the existing private backing and cannot change the kernel tables. -/
structure CallFrame (e : Edge) : Prop where
  ready : ReadyToStepAt 0 false e.after
  tables : KernelTables e.before e.after
  store : e.after.external = memStore e.before.external (pushAddr e.before) (BitVec.add e.before.RIP 5)
  changes : AgreesExcept [.reg 4, .mem (pushAddr e.before) 8, .rip] e.before e.after

theorem frameAtCall {im e ret h} (call : CryptoCall im e ret)
    (control : Control.MachineControl h e.before) : CallFrame e := by
  obtain ⟨disp, dest, code, ready, guard⟩ := CallSetup.measured_call_pre control call
  obtain ⟨i, _, ordinary⟩ := call.run
  have step := ordinary.step
  obtain ⟨ref, user, _⟩ := ordinary
  obtain ⟨u, ran, post, effect, external⟩ := engineStep_of_stepExact_legacy0 e.before pid1 ref i
    user (ready i) [] 0xe8 (immBytes 32 disp) (by simp) (legacyOpcode_of_check _ (by decide))
    (by decide) (by simp [immBytes])
    (StepEffectAt.of_models (fun lim => call_rel32_effect_step_data e.before.RIP disp (lim ▸ dest)) _ _)
    (StepExactAt.of_models (fun lim => call_rel32_effect_exact_data e.before.RIP disp (lim ▸ dest)) _ _)
    code (guard i)
  rw [step] at ran
  cases ran
  have push := CallSetup.push_of_effect (e := e) (disp := disp) effect external
  exact ⟨post.of_inputs, push.tables, push.store, by
    have same : pushAddr (attemptState e.before i.bits) = pushAddr e.before := rfl
    simpa only [callEffect, pushEffect_components, same] using effect.agrees⟩

end ProvableZdr.Gate.Proof.Crypto
