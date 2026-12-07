import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival

/-! `JumpForm.step_exact`: the exact successor of a relative JMP/Jcc. `JumpForm.step` gives only
the disjunction; this file adds the exact form. -/

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.VM

/-- Run the encoded relative JMP or Jcc at a reached instruction boundary.
The flags identify the exact successor of a conditional branch. -/
theorem JumpForm.step_exact {h s i u es} (f : JumpForm) (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (checked : f.check s.RIP = true) (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ u.external = s.external ∧ u.GPR = s.GPR ∧
      match f with
      | .jmp8 _ | .jmp32 _ => u.RIP = f.target s.RIP
      | .jcc8 cc _ | .jcc32 cc _ =>
        u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then f.target s.RIP
          else BitVec.add s.RIP (BitVec.ofNat 64 f.length) := by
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
      es = [] ∧ u.external = s.external ∧ u.GPR = s.GPR ∧ u.RIP = (eff (attemptState s i.bits)).rip := by
    obtain ⟨_,ran,_,hold,mem⟩ := engineStep_of_stepExact s pid1 ref i user ready model exactModel code guard allowed
    obtain ⟨sameState,sameEvents⟩ := Step.Result.next.inj (ran.symm.trans run)
    cases sameState
    refine ⟨sameEvents.symm,by simpa only [empty,applyWrites,List.foldl_nil] using mem,?_,hold.rip⟩
    apply Vector.ext
    intro j hj
    have gr := hold.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  cases f with
  | jmp8 d =>
    exact one (jmp_rel8_effect_step_data s.RIP d target)
      (jmp_rel8_effect_exact_data s.RIP d target) rfl rfl rfl
  | jmp32 d =>
    exact one (jmp_rel32_effect_step_data s.RIP d target)
      (jmp_rel32_effect_exact_data s.RIP d target) rfl rfl rfl
  | jcc8 cc d =>
    exact one (jcc_rel8_effect_step s.RIP cc d)
      (jcc_rel8_effect_exact s.RIP cc d) ⟨rfl,fun _ => target⟩ rfl rfl
  | jcc32 cc d =>
    exact one (jcc_rel32_effect_step s.RIP cc d)
      (jcc_rel32_effect_exact s.RIP cc d) ⟨rfl,fun _ => target⟩ rfl rfl


end ProvableZdr.Gate.Proof.CallSetup
