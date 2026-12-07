import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Iteration

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 16000

theorem costEq : cost = 294 := by decide +kernel

private theorem suffix {m b p} (h : Pre m b p) (bound : p < 512) (left : Nat)
    {i v n} (ends : i+left = 2048) (r : Registers b i v) (fr : KeptBytes m n (footprint b)) :
    ∃ w o, StepsLe Img.image (294*left) (start i v n) (block 40 (b40 Img.place_forward) w o) ∧
      Registers b 2048 w ∧ savedControls w=savedControls v ∧ KeptBytes m o (footprint b) := by
  induction left generalizing i v n with
  | zero =>
    have last : i = 2048 := by omega
    subst i
    exact ⟨v,n,StepsLe.refl _ _,r,rfl,fr⟩
  | succ left ih =>
    have hi : i < 2048 := by omega
    obtain ⟨s,n1,pair,rs,cs,fs⟩ := iterationKept h bound hi r fr
    obtain ⟨w,o,tail,reg,cw,frame⟩ := ih (by omega : i+1+left = 2048) rs fs
    refine ⟨w,o,(pair.trans tail).mono ?_,reg,cw.trans cs,frame⟩
    rw [costEq,Nat.mul_succ]
    omega

/-- One layer's entire rotary loop executes the two libm calls at all 2,048
pairs. Its memory footprint comprises two 16-KiB arrays, the two trigonometric
outputs, and 104 bytes below the forward stack pointer. -/
theorem fullKept (m : KernelData) (b : Buffers) (p : Nat) (h : Pre m b p) (bound : p < 512)
    (v : Regs) (r : Registers b 0 v) :
    ∃ w o, StepsLe Img.image 602112 (block 33 (b33 Img.place_forward) v m)
      (block 40 (b40 Img.place_forward) w o) ∧ Registers b 2048 w ∧ savedControls w=savedControls v ∧ KeptBytes m o (footprint b) :=
  suffix h bound 2048 (by decide : 0+2048 = 2048) r (KeptBytes.refl ..)

theorem full (m : KernelData) (b : Buffers) (p : Nat) (h : Pre m b p) (bound : p < 512)
    (v : Regs) (r : Registers b 0 v) :
    ∃ w o, StepsLe Img.image 602112 (block 33 (b33 Img.place_forward) v m)
      (block 40 (b40 Img.place_forward) w o) ∧ Registers b 2048 w ∧ KeptBytes m o (footprint b) := by
  obtain ⟨w,o,go,regs,_,frame⟩ := fullKept m b p h bound v r
  exact ⟨w,o,go,regs,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
