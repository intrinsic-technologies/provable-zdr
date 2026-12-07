import ProvableZdr.Gate.Contracts.CallSetup.LeafStep

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

local macro "fork_neutral " offset:num "," bytes:term "," width:num "," step:term "," model:term : tactic =>
  `(tactic|
    (apply stackNeutral_of_effect (bytes := $bytes)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) $offset $width <;> decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (fun _ => StepEffectAt.of_model $step _ _) (fun _ => StepExactAt.of_model $model _ _)
      (fun _ => rfl) (fun _ => by simp <;> decide) (fun _ _ => rfl)))

private theorem reg_400200 : StackNeutralInstruction 0x400200 0x400202 := by
  fork_neutral 0x200, [0x31,0xff], 2,
    (xor_r32_r32_effect_step 0x400200 0xff (by decide)),
    (xor_r32_r32_effect_exact 0x400200 0xff (by decide))

private theorem reg_400202 : StackNeutralInstruction 0x400202 0x400204 := by
  fork_neutral 0x202, [0x31,0xf6], 2,
    (xor_r32_r32_effect_step 0x400202 0xf6 (by decide)),
    (xor_r32_r32_effect_exact 0x400202 0xf6 (by decide))

private theorem reg_400204 : StackNeutralInstruction 0x400204 0x400206 := by
  fork_neutral 0x204, [0x31,0xd2], 2,
    (xor_r32_r32_effect_step 0x400204 0xd2 (by decide)),
    (xor_r32_r32_effect_exact 0x400204 0xd2 (by decide))

private theorem reg_400206 : StackNeutralInstruction 0x400206 0x400209 := by
  fork_neutral 0x206, [0x45,0x31,0xd2], 3,
    (xor_r32_r32_rex_effect_step 0x400206 0x45 0xd2 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400206 0x45 0xd2 (by decide) (by decide))

private theorem reg_400209 : StackNeutralInstruction 0x400209 0x40020c := by
  fork_neutral 0x209, [0x45,0x31,0xc0], 3,
    (xor_r32_r32_rex_effect_step 0x400209 0x45 0xc0 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400209 0x45 0xc0 (by decide) (by decide))

private theorem reg_40020c : StackNeutralInstruction 0x40020c 0x40020f := by
  fork_neutral 0x20c, [0x45,0x31,0xc9], 3,
    (xor_r32_r32_rex_effect_step 0x40020c 0x45 0xc9 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x40020c 0x45 0xc9 (by decide) (by decide))

private theorem reg_40020f : StackNeutralInstruction 0x40020f 0x400214 := by
  fork_neutral 0x20f, [0xb8,0x39,0,0,0], 5,
    (mov_r32_imm32_effect_step 0x40020f 0xb8 (by decide) 0x39),
    (mov_r32_imm32_effect_exact 0x40020f 0xb8 (by decide) 0x39)

def forkPreludePCs : List (BitVec 64) :=
  [0x400200, 0x400202, 0x400204, 0x400206, 0x400209, 0x40020c, 0x40020f]

/-- Every pre-syscall register instruction in the fork wrapper preserves the
caller's RSP and backing memory. The final MOV falls through to SYSCALL. -/
private theorem fork_prelude_boundary {pc : BitVec 64} (site : pc ∈ forkPreludePCs) :
    ∃ next, (next ∈ forkPreludePCs ∨ next = 0x400214) ∧ StackNeutralInstruction pc next ∧ (next = 0x400214 → pc = 0x40020f) := by
  simp only [forkPreludePCs,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x400202,by decide,reg_400200,by decide⟩
  · exact ⟨0x400204,by decide,reg_400202,by decide⟩
  · exact ⟨0x400206,by decide,reg_400204,by decide⟩
  · exact ⟨0x400209,by decide,reg_400206,by decide⟩
  · exact ⟨0x40020c,by decide,reg_400209,by decide⟩
  · exact ⟨0x40020f,by decide,reg_40020c,by decide⟩
  · exact ⟨0x400214,by decide,reg_40020f,by decide⟩

theorem fork_prelude_certificate {pc : BitVec 64} (site : pc ∈ forkPreludePCs) :
    ∃ next, (next ∈ forkPreludePCs ∨ next = 0x400214) ∧ StackNeutralInstruction pc next := by
  obtain ⟨next,range,step,_⟩ := fork_prelude_boundary site
  exact ⟨next,range,step⟩

/-- The only prelude instruction falling through to the fork SYSCALL writes
57 to EAX. The number comes from this accepted edge's CPU state. -/
theorem fork_prelude_number {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : s.RIP ∈ forkPreludePCs) (run : Engine.step P s (.run i) = .next u es)
    (target : u.RIP = 0x400214) : u.regValue .rax = 57 := by
  obtain ⟨next,_,row,last⟩ := fork_prelude_boundary site
  have pc := last ((row.frame m active rfl run).1.symm.trans target)
  let bytes : List UInt8 := [0xb8,0x39,0,0,0]
  have code : ∀ x ∈ codeRange 0x40020f bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x20f 5 <;> decide +kernel
  obtain ⟨ref,user,_⟩ := m.user active
  have ready := (m.gateAt active (pc ▸ (by decide)) (pc ▸ (by decide))).ready (pc ▸ (by decide)) i
  have fetch := m.fetch active code
  obtain ⟨encoded,bound⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from pc ▸ fetch)
    (by decide) (by decide)
  obtain ⟨v,actual,_,holds,_⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40020f 0xb8 (by decide) 57) i.tsc i.pageFaultPresent)
    (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x40020f 0xb8 (by decide) 57) i.tsc i.pageFaultPresent)
    fetch pc (refusal_of_codeAt s bytes (by decide) encoded bound)
  cases (Step.Result.next.inj (actual.symm.trans run)).1
  exact holds.writes


end ProvableZdr.Gate.Proof.CallSetup
