import ProvableZdr.Gate.Contracts.CallSetup.JumpForm

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.VM

/-- Run the encoded relative JMP or Jcc at a reached instruction boundary.
Both outcomes leave the register file and the backing store unchanged. -/
theorem JumpForm.step {h s i u es} (f : JumpForm) (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (checked : f.check s.RIP = true) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧
      (u.RIP = f.target s.RIP ∨ (f.conditional = true ∧ u.RIP = BitVec.add s.RIP (BitVec.ofNat 64 f.length))) := by
  obtain ⟨bytes,chunk,bounds,place,single,free,short,target,_,_⟩ :=
    of_decide_eq_true (show decide _ = true from checked)
  obtain ⟨ref,user,_⟩ := m.user active
  have ready := (m.gateAt active lo hi).ready single i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨fetched,low⟩ := codeAt_of_codeIn code (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s f.bytes free fetched low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have one {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
      (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (exactModel : StepExactAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (guard : pre (attemptState s i.bits))
      (empty : (eff (attemptState s i.bits)).writes = [])
      (components : (eff (attemptState s i.bits)).components = [.rip]) :
      u.external = s.external ∧ u.GPR = s.GPR ∧ u.RIP = (eff (attemptState s i.bits)).rip := by
    obtain ⟨_,ran,_,hold,mem⟩ := engineStep_of_stepExact s pid1 ref i user ready model exactModel code guard allowed
    cases (Step.Result.next.inj (ran.symm.trans run)).1
    refine ⟨by simpa only [empty,applyWrites,List.foldl_nil] using mem,?_,hold.rip⟩
    apply Vector.ext
    intro j hj
    have gr := hold.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  cases f with
  | jmp8 d =>
    obtain ⟨ext,regs,dest⟩ := one (jmp_rel8_effect_step_data s.RIP d target)
      (jmp_rel8_effect_exact_data s.RIP d target) rfl rfl rfl
    exact ⟨ext,regs,.inl dest⟩
  | jmp32 d =>
    obtain ⟨ext,regs,dest⟩ := one (jmp_rel32_effect_step_data s.RIP d target)
      (jmp_rel32_effect_exact_data s.RIP d target) rfl rfl rfl
    exact ⟨ext,regs,.inl dest⟩
  | jcc8 cc d =>
    obtain ⟨ext,regs,dest⟩ := one (jcc_rel8_effect_step s.RIP cc d)
      (jcc_rel8_effect_exact s.RIP cc d) ⟨rfl,fun _ => target⟩ rfl rfl
    refine ⟨ext,regs,?_⟩
    simp only [jccEffect,branchEffect] at dest
    split at dest
    · exact .inl dest
    · exact .inr ⟨rfl,dest⟩
  | jcc32 cc d =>
    obtain ⟨ext,regs,dest⟩ := one (jcc_rel32_effect_step s.RIP cc d)
      (jcc_rel32_effect_exact s.RIP cc d) ⟨rfl,fun _ => target⟩ rfl rfl
    refine ⟨ext,regs,?_⟩
    simp only [jccEffect,branchEffect] at dest
    split at dest
    · exact .inl dest
    · exact .inr ⟨rfl,dest⟩

/-- An instruction that decodes as a relative branch is not a RET. -/
theorem relativeBranch_not_ret {pc : Nat} {target : BitVec 64}
    (decoded : relativeBranchAt pc = some target) :
    Qemu.image.byte (0x23000 + (pc - 0x400000)) ≠ 0xc3 := by
  intro ret
  have op : (Qemu.image.byte (0x23000 + (pc - 0x400000) + 0)).toNat = 195 := by
    rw [Nat.add_zero, ret]; rfl
  unfold relativeBranchAt at decoded
  cases ok : ReleasePC.reached pc with
  | false =>
    simp only [ok, guard, bind, Option.bind, failure, Bool.false_eq_true, ite_false] at decoded
    cases decoded
  | true =>
    simp only [ok, guard, bind, Option.bind, pure, ite_true, op] at decoded
    have c1 : ¬(((195 : Nat) == 232 || (195 : Nat) == 233) = true) := by decide
    have c2 : ¬(((195 : Nat) == 235 || decide (112 ≤ 195) && decide (195 < 128)) = true) := by
      decide
    have c3 : ∀ b c : Bool, ¬((((195 : Nat) == 15) && b && c) = true) := by
      intro b c; cases b <;> cases c <;> decide
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (c3 _ _)] at decoded
    cases decoded

end ProvableZdr.Gate.Proof.CallSetup
