import ProvableZdr.Gate.Contracts.CallSetup.WrapperPrelude

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

local macro "neutral " offset:num "," bytes:term "," width:num "," step:term "," model:term : tactic =>
  `(tactic|
    (apply stackNeutral_of_effect (bytes := $bytes)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) $offset $width <;> decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (fun _ => StepEffectAt.of_model $step _ _) (fun _ => StepExactAt.of_model $model _ _)
      (fun _ => rfl) (fun _ => by simp <;> decide) (fun _ _ => rfl)))

private theorem rowe0 : StackNeutralInstruction 0x4000e0 0x4000e3 := by
  neutral 0xe0, [0x48,0x89,0xf2], 3,
    (mov_r64_r64_effect_step 0x4000e0 0x48 0xf2 (by decide) (by decide)),
    (mov_r64_r64_effect_exact 0x4000e0 0x48 0xf2 (by decide) (by decide))

private theorem rowe3 : StackNeutralInstruction 0x4000e3 0x4000e8 := by
  neutral 0xe3, [0xbe,0,0x0a,0x20,0xc0], 5,
    (mov_r32_imm32_effect_step 0x4000e3 0xbe (by decide) 0xc0200a00),
    (mov_r32_imm32_effect_exact 0x4000e3 0xbe (by decide) 0xc0200a00)

private theorem rowe8 : StackNeutralInstruction 0x4000e8 0x4000eb := by
  neutral 0xe8, [0x45,0x31,0xd2], 3,
    (xor_r32_r32_rex_effect_step 0x4000e8 0x45 0xd2 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x4000e8 0x45 0xd2 (by decide) (by decide))

private theorem roweb : StackNeutralInstruction 0x4000eb 0x4000ee := by
  neutral 0xeb, [0x45,0x31,0xc0], 3,
    (xor_r32_r32_rex_effect_step 0x4000eb 0x45 0xc0 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x4000eb 0x45 0xc0 (by decide) (by decide))

private theorem rowee : StackNeutralInstruction 0x4000ee 0x4000f1 := by
  neutral 0xee, [0x45,0x31,0xc9], 3,
    (xor_r32_r32_rex_effect_step 0x4000ee 0x45 0xc9 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x4000ee 0x45 0xc9 (by decide) (by decide))

private theorem rowf1 : StackNeutralInstruction 0x4000f1 0x4000f6 := by
  neutral 0xf1, [0xb8,16,0,0,0], 5,
    (mov_r32_imm32_effect_step 0x4000f1 0xb8 (by decide) 16),
    (mov_r32_imm32_effect_exact 0x4000f1 0xb8 (by decide) 16)

private abbrev sites : List (BitVec 64) :=
  [0x4000e0,0x4000e3,0x4000e8,0x4000eb,0x4000ee,0x4000f1]

/-- Measured six-instruction NSM ioctl wrapper and its x86-64 syscall number. -/
def ioctlPrelude : SyscallPrelude where
  entry := 0x4000e0
  issue := 0x4000f6
  number := 16
  numberFits := by decide
  sites := sites
  begins := by decide
  distinct := by decide
  measured := by decide +kernel
  retSite := by unfold WrapperRetSite; decide +kernel
  frame pc mem := by
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0x4000e3,by decide,rowe0⟩
    · exact ⟨0x4000e8,by decide,rowe3⟩
    · exact ⟨0x4000eb,by decide,rowe8⟩
    · exact ⟨0x4000ee,by decide,roweb⟩
    · exact ⟨0x4000f1,by decide,rowee⟩
    · exact ⟨0x4000f6,by decide,rowf1⟩
  syscallNumber {h s i u es} m sel mem run dest := by
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with ip | ip | ip | ip | ip | ip
    · exact (by decide : (0x4000e3 : BitVec 64) ≠ 0x4000f6) ((rowe0.frame m sel ip run).1.symm.trans dest) |>.elim
    · exact (by decide : (0x4000e8 : BitVec 64) ≠ 0x4000f6) ((rowe3.frame m sel ip run).1.symm.trans dest) |>.elim
    · exact (by decide : (0x4000eb : BitVec 64) ≠ 0x4000f6) ((rowe8.frame m sel ip run).1.symm.trans dest) |>.elim
    · exact (by decide : (0x4000ee : BitVec 64) ≠ 0x4000f6) ((roweb.frame m sel ip run).1.symm.trans dest) |>.elim
    · exact (by decide : (0x4000f1 : BitVec 64) ≠ 0x4000f6) ((rowee.frame m sel ip run).1.symm.trans dest) |>.elim
    · have code : ∀ x ∈ codeRange 0x4000f1 [0xb8,16,0,0,0], x ∈ Img.code := by
        apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xf1 5 <;> decide +kernel
      obtain ⟨task,live,_⟩ := m.user sel
      have ready := (m.gateAt sel (ip ▸ (by decide)) (ip ▸ (by decide))).ready (ip ▸ (by decide)) i
      have fetch := m.fetch sel code
      obtain ⟨enc,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP [0xb8,16,0,0,0]) s from ip ▸ fetch)
        (by decide) (by decide)
      obtain ⟨_,actual,_,holds,_⟩ := engineStep_of_stepExact s pid1 task i live ready
        (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x4000f1 0xb8 (by decide) 16) _ _)
        (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x4000f1 0xb8 (by decide) 16) _ _)
        fetch ip (refusal_of_codeAt s _ (by decide) enc low)
      cases (Step.Result.next.inj (actual.symm.trans run)).1
      exact holds.writes

end ProvableZdr.Gate.Contracts.Wire
