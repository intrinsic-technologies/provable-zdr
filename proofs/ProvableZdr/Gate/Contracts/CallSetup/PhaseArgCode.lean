import ProvableZdr.Gate.Contracts.CallSetup.PhaseCallHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- The register result and kernel-data frame of an actual caller instruction. -/
def RdiStep (pc : BitVec 64) (update : BitVec 64 → BitVec 64) : Prop :=
  ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es → u.external = s.external ∧ u.regValue .rdi = update (s.regValue .rdi)

private theorem from_effect {pc bytes update} {eff : KernelState → X86Proofs.Effect}
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (valid : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (free : refusalFree bytes = true) (short : bytes.length < 2^32)
    (model : ∀ i : StepInputs, StepEffectAt i.tsc i.pageFaultPresent (fun s => s.RIP = pc) (codeRange pc bytes) eff)
    (precise : ∀ i : StepInputs, StepExactAt i.tsc i.pageFaultPresent (fun s => s.RIP = pc) (codeRange pc bytes) eff)
    (external : ∀ s t : KernelState, (applyWrites s (eff t).writes).external = s.external)
    (result : ∀ (t s u : KernelState), (eff t).Holds s u → u.regValue .rdi = update (s.regValue .rdi)) :
    RdiStep pc update := by
  intro h s i u es machine active ip run
  obtain ⟨ref,user,_⟩ := machine.user active
  have ready := (machine.gateAt active (ip ▸ valid.1) (ip ▸ valid.2.1)).ready (ip ▸ valid.2.2) i
  have fetch := machine.fetch active text
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from ip ▸ fetch) (refusalFree_ne_nil free) short
  obtain ⟨v,ran,_,holds,mem⟩ := engineStep_of_stepExact s pid1 ref i user ready (model i) (precise i) fetch ip
    (refusal_of_codeAt s bytes free encoded low)
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  exact ⟨mem.trans (external _ _),result _ _ _ holds⟩

local macro "rdi_row " offset:num "," bytes:term "," width:num "," step:term "," model:term : tactic =>
  `(tactic|
    (apply from_effect (bytes := $bytes)
       (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
             (by simp [Img.sections]) $offset $width <;> decide +kernel)
       (by decide +kernel) (by decide) (by decide)
       (fun _ => StepEffectAt.of_model $step _ _) (fun _ => StepExactAt.of_model $model _ _)
       (fun _ _ => rfl)
     intro t s u holds
     first | exact holds.writes | exact holds.agrees.agree (.reg 7) (by simp <;> decide) rfl))

/-- All six caller paths install the session pointer in RDI on their first step. -/
theorem phase_load_rdi (site : PhaseCaller) : RdiStep (site.path.pc 0) (fun _ => 0x44e040) := by
  cases site
  · rdi_row 0xd32, [0x48,0xc7,0xc7,0x40,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400d32 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040), (mov_r64_imm32_effect_exact 0x400d32 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · rdi_row 0xda8, [0x48,0xc7,0xc7,0x40,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400da8 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040), (mov_r64_imm32_effect_exact 0x400da8 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · rdi_row 0xe30, [0x48,0xc7,0xc7,0x40,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400e30 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040), (mov_r64_imm32_effect_exact 0x400e30 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · rdi_row 0xe89, [0x48,0xc7,0xc7,0x40,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400e89 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040), (mov_r64_imm32_effect_exact 0x400e89 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · rdi_row 0xeb5, [0x48,0xc7,0xc7,0x40,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400eb5 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040), (mov_r64_imm32_effect_exact 0x400eb5 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · rdi_row 0xfb8, [0x48,0xc7,0xc7,0x40,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400fb8 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040), (mov_r64_imm32_effect_exact 0x400fb8 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)

private theorem preserve1 (site : PhaseCaller) : RdiStep (site.path.pc 1) id := by
  cases site
  · rdi_row 0xd39, [0x48,0xc7,0xc6,0x08,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400d39 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008), (mov_r64_imm32_effect_exact 0x400d39 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · rdi_row 0xdaf, [0x48,0xc7,0xc6,0x08,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400daf 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008), (mov_r64_imm32_effect_exact 0x400daf 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · rdi_row 0xe37, [0x48,0xc7,0xc6,0x08,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400e37 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008), (mov_r64_imm32_effect_exact 0x400e37 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · rdi_row 0xe90, [0x48,0xc7,0xc6,0x08,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400e90 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008), (mov_r64_imm32_effect_exact 0x400e90 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · rdi_row 0xebc, [0x48,0xc7,0xc6,0x08,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400ebc 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008), (mov_r64_imm32_effect_exact 0x400ebc 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · rdi_row 0xfbf, [0x48,0xc7,0xc6,0x08,0xe0,0x44,0x00], 7,
    (mov_r64_imm32_effect_step 0x400fbf 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008), (mov_r64_imm32_effect_exact 0x400fbf 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)

private theorem preserve2 (site : PhaseCaller) : RdiStep (site.path.pc 2) id := by
  cases site
  · rdi_row 0xd40, [0xba,0x01,0x00,0x00,0x00], 5,
    (mov_r32_imm32_effect_step 0x400d40 0xba (by decide) 0x01), (mov_r32_imm32_effect_exact 0x400d40 0xba (by decide) 0x01)
  · rdi_row 0xdb6, [0xba,0x03,0x00,0x00,0x00], 5,
    (mov_r32_imm32_effect_step 0x400db6 0xba (by decide) 0x03), (mov_r32_imm32_effect_exact 0x400db6 0xba (by decide) 0x03)
  · rdi_row 0xe3e, [0xba,0x85,0x00,0x00,0x00], 5,
    (mov_r32_imm32_effect_step 0x400e3e 0xba (by decide) 0x85), (mov_r32_imm32_effect_exact 0x400e3e 0xba (by decide) 0x85)
  · rdi_row 0xe97, [0x44,0x89,0xe2], 3,
    (mov_r32_r32_rex_effect_step 0x400e97 0x44 0xe2 (by decide) (by decide)), (mov_r32_r32_rex_effect_exact 0x400e97 0x44 0xe2 (by decide) (by decide))
  · rdi_row 0xec3, [0xba,0x82,0x00,0x00,0x00], 5,
    (mov_r32_imm32_effect_step 0x400ec3 0xba (by decide) 0x82), (mov_r32_imm32_effect_exact 0x400ec3 0xba (by decide) 0x82)
  · rdi_row 0xfc6, [0xba,0x04,0x00,0x00,0x00], 5,
    (mov_r32_imm32_effect_step 0x400fc6 0xba (by decide) 0x04), (mov_r32_imm32_effect_exact 0x400fc6 0xba (by decide) 0x04)

private theorem preserve3 (site : PhaseCaller) : RdiStep (site.path.pc 3) id := by
  cases site
  · rdi_row 0xd45, [0x4c,0x89,0xf1], 3,
    (mov_r64_r64_effect_step 0x400d45 0x4c 0xf1 (by decide) (by decide)), (mov_r64_r64_effect_exact 0x400d45 0x4c 0xf1 (by decide) (by decide))
  · rdi_row 0xdbb, [0x4c,0x89,0xf1], 3,
    (mov_r64_r64_effect_step 0x400dbb 0x4c 0xf1 (by decide) (by decide)), (mov_r64_r64_effect_exact 0x400dbb 0x4c 0xf1 (by decide) (by decide))
  · rdi_row 0xe43, [0x31,0xc9], 2,
    (xor_r32_r32_effect_step 0x400e43 0xc9 (by decide)), (xor_r32_r32_effect_exact 0x400e43 0xc9 (by decide))
  · rdi_row 0xe9a, [0x4c,0x89,0xf1], 3,
    (mov_r64_r64_effect_step 0x400e9a 0x4c 0xf1 (by decide) (by decide)), (mov_r64_r64_effect_exact 0x400e9a 0x4c 0xf1 (by decide) (by decide))
  · rdi_row 0xec8, [0x31,0xc9], 2,
    (xor_r32_r32_effect_step 0x400ec8 0xc9 (by decide)), (xor_r32_r32_effect_exact 0x400ec8 0xc9 (by decide))
  · rdi_row 0xfcb, [0x4c,0x89,0xf1], 3,
    (mov_r64_r64_effect_step 0x400fcb 0x4c 0xf1 (by decide) (by decide)), (mov_r64_r64_effect_exact 0x400fcb 0x4c 0xf1 (by decide) (by decide))

/-- The other three instructions at each caller preserve the session pointer. -/
theorem phase_keep_rdi (site : PhaseCaller) {pc} (mem : pc ∈ [site.path.pc 1,site.path.pc 2,site.path.pc 3]) :
    RdiStep pc id := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact preserve1 site
  · exact preserve2 site
  · exact preserve3 site

end ProvableZdr.Gate.Proof.CallSetup
