import ProvableZdr.Gate.Contracts.CallSetup.WrapperRows

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CallSetup

private def DrawArgumentsAt (pc next : BitVec 64) (src : KernelState → BitVec 64) : Prop :=
  ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es →
    u.RIP = next ∧ u.external = s.external ∧ u.regValue .rdi = src s ∧ u.regValue .rbp = s.regValue .rbp

private theorem from_effect {pc next bytes} {src : KernelState → BitVec 64} {eff : KernelState → X86Proofs.Effect}
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (valid : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (free : refusalFree bytes = true) (short : bytes.length < 2^32)
    (model : ∀ i : StepInputs, StepEffectAt i.tsc i.pageFaultPresent (fun s => s.RIP = pc) (codeRange pc bytes) eff)
    (precise : ∀ i : StepInputs, StepExactAt i.tsc i.pageFaultPresent (fun s => s.RIP = pc) (codeRange pc bytes) eff)
    (finish : ∀ t : KernelState, (eff t).rip = next)
    (external : ∀ s t : KernelState, (applyWrites s (eff t).writes).external = s.external)
    (result : ∀ (t s u : KernelState), (eff t).Holds s u → (∀ r, t.regValue r = s.regValue r) → u.regValue .rdi = src s ∧ u.regValue .rbp = s.regValue .rbp) :
    DrawArgumentsAt pc next src := by
  intro h s i u es machine active ip run
  obtain ⟨ref,user,_⟩ := machine.user active
  have ready := (machine.gateAt active (ip ▸ valid.1) (ip ▸ valid.2.1)).ready (ip ▸ valid.2.2) i
  have fetch := machine.fetch active text
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from ip ▸ fetch) (refusalFree_ne_nil free) short
  obtain ⟨v,ran,_,holds,mem⟩ := engineStep_of_stepExact s pid1 ref i user ready (model i) (precise i) fetch ip
    (refusal_of_codeAt s bytes free encoded low)
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  exact ⟨holds.rip.trans (finish _),mem.trans (external _ _),result _ _ _ holds (fun _ => rfl)⟩

local macro "draw_row " offset:num "," bytes:term "," width:num "," step:term "," model:term : tactic =>
  `(tactic|
    (apply from_effect (bytes := $bytes)
       (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
             (by simp [Img.sections]) $offset $width <;> decide +kernel)
       (by decide +kernel) (by decide) (by decide)
       (fun _ => StepEffectAt.of_model $step _ _) (fun _ => StepExactAt.of_model $model _ _)
       (fun _ => rfl) (fun _ _ => rfl)
     intro t s u holds regs
     constructor
     · first | exact (show u.regValue .rdi = t.regValue .rbp from holds.writes).trans (regs .rbp) | exact holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl
     · exact holds.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl))

/-- The instruction immediately before the getrandom CALL copies the seed
register into the Linux buffer argument. -/
theorem attest_draw_argument_move {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (pc : s.RIP = 0x401450) (ran : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .rdi = s.regValue .rbp ∧ u.regValue .rbp = s.regValue .rbp := by
  have code : DrawArgumentsAt 0x401450 0x401453 (fun t => t.regValue .rbp) := by
    draw_row 0x1450, [0x48,0x89,0xef], 3,
      (mov_r64_r64_effect_step 0x401450 0x48 0xef (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x401450 0x48 0xef (by decide) (by decide))
  exact (code m sel pc ran).2

/-- The remaining measured getrandom instructions up to the SYSCALL. -/
def attestDrawRemaining (pc : BitVec 64) : List (BitVec 64) :=
  getrandomPrelude.sites.dropWhile (fun p => p != pc)

/-- Each wrapper instruction removes exactly the current PC from the
remaining prelude and frames the buffer registers. -/
theorem attest_draw_wrapper_step {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP ∈ getrandomPrelude.sites) (ran : Engine.step P s (.run i) = .next u es) :
    (u.RIP ∈ getrandomPrelude.sites ∨ u.RIP = getrandomPrelude.issue) ∧
    attestDrawRemaining s.RIP = s.RIP :: attestDrawRemaining u.RIP ∧
    u.external = s.external ∧ u.regValue .rdi = s.regValue .rdi ∧ u.regValue .rbp = s.regValue .rbp := by
  change s.RIP ∈ [0x400140,0x400145,0x400147,0x40014a,0x40014d,0x400150] at ip
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ip
  rcases ip with pc | pc | pc | pc | pc | pc
  · have code : DrawArgumentsAt 0x400140 0x400145 (fun t => t.regValue .rdi) := by
      draw_row 0x140, [0xbe,0x20,0x0,0x0,0x0], 5,
        (mov_r32_imm32_effect_step 0x400140 0xbe (by decide) 0x20),
        (mov_r32_imm32_effect_exact 0x400140 0xbe (by decide) 0x20)
    obtain ⟨next,regs⟩ := code m sel pc ran
    exact ⟨next ▸ (by decide),by rw [pc,next]; rfl,regs⟩
  · have code : DrawArgumentsAt 0x400145 0x400147 (fun t => t.regValue .rdi) := by
      draw_row 0x145, [0x31,0xd2], 2,
        (xor_r32_r32_effect_step 0x400145 0xd2 (by decide)),
        (xor_r32_r32_effect_exact 0x400145 0xd2 (by decide))
    obtain ⟨next,regs⟩ := code m sel pc ran
    exact ⟨next ▸ (by decide),by rw [pc,next]; rfl,regs⟩
  · have code : DrawArgumentsAt 0x400147 0x40014a (fun t => t.regValue .rdi) := by
      draw_row 0x147, [0x45,0x31,0xd2], 3,
        (xor_r32_r32_rex_effect_step 0x400147 0x45 0xd2 (by decide) (by decide)),
        (xor_r32_r32_rex_effect_exact 0x400147 0x45 0xd2 (by decide) (by decide))
    obtain ⟨next,regs⟩ := code m sel pc ran
    exact ⟨next ▸ (by decide),by rw [pc,next]; rfl,regs⟩
  · have code : DrawArgumentsAt 0x40014a 0x40014d (fun t => t.regValue .rdi) := by
      draw_row 0x14a, [0x45,0x31,0xc0], 3,
        (xor_r32_r32_rex_effect_step 0x40014a 0x45 0xc0 (by decide) (by decide)),
        (xor_r32_r32_rex_effect_exact 0x40014a 0x45 0xc0 (by decide) (by decide))
    obtain ⟨next,regs⟩ := code m sel pc ran
    exact ⟨next ▸ (by decide),by rw [pc,next]; rfl,regs⟩
  · have code : DrawArgumentsAt 0x40014d 0x400150 (fun t => t.regValue .rdi) := by
      draw_row 0x14d, [0x45,0x31,0xc9], 3,
        (xor_r32_r32_rex_effect_step 0x40014d 0x45 0xc9 (by decide) (by decide)),
        (xor_r32_r32_rex_effect_exact 0x40014d 0x45 0xc9 (by decide) (by decide))
    obtain ⟨next,regs⟩ := code m sel pc ran
    exact ⟨next ▸ (by decide),by rw [pc,next]; rfl,regs⟩
  · have code : DrawArgumentsAt 0x400150 0x400155 (fun t => t.regValue .rdi) := by
      draw_row 0x150, [0xb8,0x3e,0x1,0x0,0x0], 5,
        (mov_r32_imm32_effect_step 0x400150 0xb8 (by decide) 0x13e),
        (mov_r32_imm32_effect_exact 0x400150 0xb8 (by decide) 0x13e)
    obtain ⟨next,regs⟩ := code m sel pc ran
    exact ⟨next ▸ (by decide),by rw [pc,next]; rfl,regs⟩

/-- Every measured instruction before getrandom's SYSCALL retains the buffer
argument and its callee-saved source. -/
theorem attest_draw_wrapper_registers {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP ∈ getrandomPrelude.sites) (ran : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .rdi = s.regValue .rdi ∧ u.regValue .rbp = s.regValue .rbp := by
  exact (attest_draw_wrapper_step m sel ip ran).2.2

end ProvableZdr.Gate.Proof.Receive
