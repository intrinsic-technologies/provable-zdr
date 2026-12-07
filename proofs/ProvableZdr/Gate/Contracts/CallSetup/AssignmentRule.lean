import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAssignment

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

macro "gate_assignment " pc:num ", " n:num ", " dst:term ", " src:term ", " one:term ", " two:term : term =>
  `(by
    refine AssignmentRule.ofModel $pc $dst $src _ _ ?_ (by decide +kernel) (by decide +kernel) (by decide)
      (by intro _ _; rfl) ?_ (fun i => ⟨StepEffectAt.of_model $one i.tsc i.pageFaultPresent,
        StepExactAt.of_model $two i.tsc i.pageFaultPresent⟩)
    · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) ($pc-0x400000) $n <;> decide +kernel
    · intro s bits u holds g
      have other := holds.agrees.agree (.reg (BitVec.ofNat 5 g.fin.val))
      cases g <;> first
      | exact holds.writes
      | exact other (by change ¬ _ ∈ [Component.reg _,Component.rip]; decide) rfl
      | exact other (by change ¬ _ ∈ [Component.reg _,Component.flags,Component.rip]; decide) rfl
      | (change u.regValue $dst = 0
         let x := (Operand.reg (BitVec.ofNat 5 ($dst : Syntax.Reg).fin.val) : Operand 32).read (attemptState s bits)
         exact (show u.regValue $dst = BitVec.setWidth 64 (x ^^^ x) from holds.writes).trans (by simp)))

end ProvableZdr.Gate.Proof.CallSetup
