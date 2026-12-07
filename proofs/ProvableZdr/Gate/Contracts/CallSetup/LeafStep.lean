import ProvableZdr.Gate.Contracts.CallSetup.ImageWipe
import LinuxUserProofs.Lift.Engine

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- An instruction with certified x86 semantics, an unchanged RSP, and no
kernel-data writes. The certificate suffices at an arbitrary reached source
of an actual ordinary edge. -/
structure StackNeutralInstruction (pc next : BitVec 64) : Prop where
  frame : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es → u.RIP = next ∧ stackPtr u = stackPtr s ∧ u.external = s.external

theorem stackNeutral_of_effect {pc next bytes} {eff : KernelState → X86Proofs.Effect}
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (gate : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (free : refusalFree bytes = true) (short : bytes.length < 2^32)
    (step : ∀ i : StepInputs, StepEffectAt i.tsc i.pageFaultPresent (fun s => s.RIP = pc) (codeRange pc bytes) eff)
    (exactly : ∀ i : StepInputs, StepExactAt i.tsc i.pageFaultPresent (fun s => s.RIP = pc) (codeRange pc bytes) eff)
    (rip : ∀ t, (eff t).rip = next)
    (sp : ∀ t, Component.reg 4 ∉ (eff t).components)
    (external : ∀ (t s : KernelState), (applyWrites s (eff t).writes).external = s.external) :
    StackNeutralInstruction pc next := by
  constructor
  intro h s i u es machine active atPC actual
  obtain ⟨task,live,_⟩ := machine.user active
  have ready := (machine.gateAt active (atPC ▸ gate.1) (atPC ▸ gate.2.1)).ready (atPC ▸ gate.2.2) i
  have fetch := machine.fetch active text
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from atPC ▸ fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v,run,_,holds,stored⟩ := engineStep_of_stepExact s pid1 task i live ready (step i) (exactly i)
    fetch atPC (refusal_of_codeAt s bytes free encoded low)
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  exact ⟨holds.rip.trans (rip _), holds.agrees.agree (.reg 4) (sp _) rfl, stored.trans (external _ _)⟩

local macro "neutral_code " offset:num "," length:num : tactic =>
  `(tactic|
    (apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) $offset $length <;> decide +kernel))

local macro "wipe_sub " offset:num : tactic =>
  `(tactic|
    (apply stackNeutral_of_effect (bytes := [0x48,0x29,0xf9])
       (by neutral_code $offset,3) (by decide +kernel) (by decide) (by decide)
       (fun _ => StepEffectAt.of_model (sub_r64_r64_effect_step _ 0x48 0xf9 (by decide) (by decide)) _ _)
       (fun _ => StepExactAt.of_model (sub_r64_r64_effect_exact _ 0x48 0xf9 (by decide) (by decide)) _ _)
       (fun _ => rfl) (fun _ => by simp <;> decide) (fun _ _ => rfl)))

local macro "wipe_lea " offset:num "," reg:num "," disp:num "," bytes:term : tactic =>
  `(tactic|
    (apply stackNeutral_of_effect (bytes := $bytes)
       (by neutral_code $offset,7) (by decide +kernel) (by decide) (by decide)
       (fun _ => StepEffectAt.of_model (lea_r64_effect_step _ 0x48 (by decide) $reg (.rip $disp)
         (by decide) (by decide) (by decide)) _ _)
       (fun _ => StepExactAt.of_model (lea_r64_effect_exact _ 0x48 (by decide) $reg (.rip $disp)
         (by decide) (by decide) (by decide)) _ _)
       (fun _ => rfl) (fun _ => by simp <;> decide) (fun _ _ => rfl)))

end ProvableZdr.Gate.Proof.CallSetup
