import ProvableZdr.Llama2c.Img.Evals412
import ProvableZdr.Llama2c.Musl.Libm.Scratch

namespace ProvableZdr.Llama2c.Musl.Libm.MathFlow
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

set_option maxRecDepth 12000

/-- Constants and sign-mask alignment in the overflow and underflow helpers. -/
structure Reads (π : Placement) (m : KernelData) : Prop where
  x0 : Readable m ((placement π.sym "__math_xflowf").pc Img.Fn.__math_xflowf.code 3 + 7 + ((placement π.sym "__math_xflowf").rel32 Img.Fn.__math_xflowf.code 0).signExtend 64) 16
  x0Align : HMod.hMod ((placement π.sym "__math_xflowf").pc Img.Fn.__math_xflowf.code 3 + 7 + ((placement π.sym "__math_xflowf").rel32 Img.Fn.__math_xflowf.code 0).signExtend 64).toNat (16 : Nat) = 0
  o0 : Readable m ((placement π.sym "__math_oflowf").pc Img.Fn.__math_oflowf.code 0 + 8 + ((placement π.sym "__math_oflowf").rel32 Img.Fn.__math_oflowf.code 0).signExtend 64) 4
  u0 : Readable m ((placement π.sym "__math_uflowf").pc Img.Fn.__math_uflowf.code 0 + 8 + ((placement π.sym "__math_uflowf").rel32 Img.Fn.__math_uflowf.code 0).signExtend 64) 4

structure Lookups (img : Image KernelData) (π : Placement) : Prop where
  xflow : img.func "__math_xflowf" = some (Img.Fn.__math_xflowf.ir (placement π.sym "__math_xflowf"))
  overflow : img.func "__math_oflowf" = some (Img.Fn.__math_oflowf.ir (placement π.sym "__math_oflowf"))
  underflow : img.func "__math_uflowf" = some (Img.Fn.__math_uflowf.ir (placement π.sym "__math_uflowf"))

variable {img : Image KernelData} {π : Placement} (look : Lookups img π)

abbrev FrameAt (sym : Sym) (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v, Scratch.Ready img.code (Reads π) 4 c v → Readable c.mem (Scratch.address c 4) 4 →
    Blocks.Run img (Scratch.post 4 c) n ⟨sym, b, 0, ⟨v, body, c.mem⟩, []⟩

namespace Xflow
open Img.Fn.__math_xflowf

include look

private theorem at2 : FrameAt (π := π) (img := img) "__math_xflowf" 2 (b2 (placement π.sym "__math_xflowf")) 4 := by
  intro c v h scratch
  apply Blocks.block look.xflow (b := 2) (k := 4) (n := 0) (by decide : max 1 (counts 2).length ≤ 4)
  rw [Thread.blockStep_enter look.xflow, b2_eval]
  have slot : Value.get 64 v[4] - 4 = Scratch.address c 4 := by
    rw [h.keep.2.1]
    rfl
  simp only [h.mask, slot, h.write, readable_memStore_iff, scratch, h.load (w := 32) _ rfl, h.returnable.1, h.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply Scratch.finish h
  · exact KeptBytes.store ..
  all_goals first | rfl | scalar_controls v

private theorem at1 : FrameAt (π := π) (img := img) "__math_xflowf" 1 (b1 (placement π.sym "__math_xflowf")) 6 := by
  intro c v h scratch
  apply Blocks.block look.xflow (b := 1) (k := 2) (n := 4) (by decide : max 1 (counts 1).length ≤ 2)
  rw [Thread.blockStep_enter look.xflow, b1_eval]
  try extract_lets
  simp only [h.coeffs.x0, h.coeffs.x0Align, and_self, ↓reduceIte]
  apply Blocks.go look.xflow (body := b2 (placement π.sym "__math_xflowf")) rfl
  refine at2 look c _ (h.next ?_) scratch
  scalar_keep_regs v

theorem at0 : FrameAt (π := π) (img := img) "__math_xflowf" 0 (b0 (placement π.sym "__math_xflowf")) 9 := by
  intro c v h scratch
  apply Blocks.block look.xflow (b := 0) (k := 3) (n := 6) (by decide : max 1 (counts 0).length ≤ 3)
  rw [Thread.blockStep_enter look.xflow, b0_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.xflow (body := b2 (placement π.sym "__math_xflowf")) rfl
    apply Blocks.Run.mono (n := 4) (bound := by decide)
    refine at2 look c _ (h.next ?_) scratch
    scalar_keep_regs v
  · apply Blocks.go look.xflow (body := b1 (placement π.sym "__math_xflowf")) rfl
    refine at1 look c _ (h.next ?_) scratch
    scalar_keep_regs v

end Xflow

namespace Overflow
open Img.Fn.__math_oflowf

include look

theorem at0 : FrameAt (π := π) (img := img) "__math_oflowf" 0 (b0 (placement π.sym "__math_oflowf")) 11 := by
  intro c v h scratch
  apply Blocks.block look.overflow (b := 0) (k := 2) (n := 9) (by decide : max 1 (counts 0).length ≤ 2)
  rw [Thread.blockStep_enter look.overflow, b0_eval]
  try extract_lets
  simp only [h.coeffs.o0, ↓reduceIte]
  apply Blocks.tail (body := Img.Fn.__math_xflowf.b0 (placement π.sym "__math_xflowf")) look.xflow rfl
  refine Xflow.at0 look c _ (h.next ?_) scratch
  scalar_keep_regs v

end Overflow

namespace Underflow
open Img.Fn.__math_uflowf

include look

theorem at0 : FrameAt (π := π) (img := img) "__math_uflowf" 0 (b0 (placement π.sym "__math_uflowf")) 11 := by
  intro c v h scratch
  apply Blocks.block look.underflow (b := 0) (k := 2) (n := 9) (by decide : max 1 (counts 0).length ≤ 2)
  rw [Thread.blockStep_enter look.underflow, b0_eval]
  try extract_lets
  simp only [h.coeffs.u0, ↓reduceIte]
  apply Blocks.tail (body := Img.Fn.__math_xflowf.b0 (placement π.sym "__math_xflowf")) look.xflow rfl
  refine Xflow.at0 look c _ (h.next ?_) scratch
  scalar_keep_regs v

end Underflow

end ProvableZdr.Llama2c.Musl.Libm.MathFlow
