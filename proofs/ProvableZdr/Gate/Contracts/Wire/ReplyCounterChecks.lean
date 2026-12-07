import ProvableZdr.Gate.Contracts.Wire.ReplyCounter
import ProvableZdr.Gate.Contracts.Wire.ReplyCounterLoad
import X86Proofs.Lift.Generated.Footprints.Cmp

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86.Helpers

theorem reply_counter_compare_flags {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = 0x400f95) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400f99 ∧
      u.regValue .rax = s.regValue .rax ∧ u.external = s.external ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax == -1) := by
  let bytes : List UInt8 := [0x48,0x83,0xf8,0xff]
  have machine := inv.endpoint.refined.machine
  have gate := machine.gateAt active (pc ▸ (by decide)) (pc ▸ (by decide))
  have textIn : ∀ x ∈ codeRange 0x400f95 bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0xf95 4 <;> decide +kernel
  have fetch := machine.fetch active textIn
  have code : CodeIn (codeRange s.RIP bytes) s := pc ▸ fetch
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  obtain ⟨task,live,_⟩ := machine.user active
  obtain ⟨u,run,_,holds,ext⟩ := engineStep_of_stepExact s pid1 task i live
    (gate.ready (pc ▸ (by decide)) i)
    (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400f95 0x48 0xf8 0xff (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400f95 0x48 0xf8 0xff (by decide) (by decide) (by decide)) _ _)
    fetch pc (refusal_of_codeAt s bytes (by decide) encoded low)
  have zf := holds.flags.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) (-1 : BitVec 64)).ZF at zf
  exact ⟨u,run,holds.rip,holds.agrees.agree (.reg 0) (by simp) rfl,ext,zf.trans (cmpSpec_ZF ..)⟩

theorem reply_counter_compare {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = 0x400f95) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400f99 ∧
      u.regValue .rax = s.regValue .rax ∧ u.external = s.external := by
  obtain ⟨u,step,rip,word,frame,_⟩ := reply_counter_compare_flags inv active pc i
  exact ⟨u,step,rip,word,frame⟩

theorem reply_counter_branch {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = 0x400f99) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then 0x4009a6 else 0x400f9f) ∧
      u.regValue .rax = s.regValue .rax ∧ u.external = s.external := by
  let bytes : List UInt8 := [0x0f,0x84,0x07,0xfa,0xff,0xff]
  have machine := inv.endpoint.refined.machine
  have gate := machine.gateAt active (pc ▸ (by decide)) (pc ▸ (by decide))
  have textIn : ∀ x ∈ codeRange 0x400f99 bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0xf99 6 <;> decide +kernel
  have fetch := machine.fetch active textIn
  have code : CodeIn (codeRange s.RIP bytes) s := pc ▸ fetch
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  obtain ⟨task,live,_⟩ := machine.user active
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u,run,_,holds,ext⟩ := engineStep_of_stepExact s pid1 task i live
    (gate.ready (pc ▸ (by decide)) i)
    (jcc_rel32_effect_step (σ := KernelData) 0x400f99 4 0xfffffa07)
    (jcc_rel32_effect_exact (σ := KernelData) 0x400f99 4 0xfffffa07)
    fetch ⟨pc,fun _ => by change _ < 2^47; decide⟩ (refusal_of_codeAt s bytes (by decide) encoded low)
  exact ⟨u,run,holds.rip,holds.agrees.agree (.reg 0) (by simp [jccEffect]) rfl,ext⟩

end ProvableZdr.Gate.Proof.GateCase
