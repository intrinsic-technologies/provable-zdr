import ProvableZdr.Llama2c.Img.Evals207
import ProvableZdr.Llama2c.Img.Evals208
import ProvableZdr.Llama2c.Img.Evals209
import ProvableZdr.Llama2c.Musl.Libm.MathFlow

namespace ProvableZdr.Llama2c.Musl.Libm.Expf
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

set_option maxRecDepth 12000

/-- The frozen scalar constants and the 32-entry exp2 table. -/
structure Reads (π : Placement) (m : KernelData) : Prop extends MathFlow.Reads π m where
  e8 : Readable m (π.pc Img.Fn.expf.code 39 + 8 + (π.rel32 Img.Fn.expf.code 8).signExtend 64) 4
  e7 : Readable m (π.pc Img.Fn.expf.code 37 + 7 + (π.rel32 Img.Fn.expf.code 7).signExtend 64) 4
  e0 : Readable m (π.pc Img.Fn.expf.code 8 + 8 + (π.rel32 Img.Fn.expf.code 0).signExtend 64) 8
  e1 : Readable m (π.pc Img.Fn.expf.code 9 + 8 + (π.rel32 Img.Fn.expf.code 1).signExtend 64) 8
  e3 : Readable m (π.pc Img.Fn.expf.code 15 + 8 + (π.rel32 Img.Fn.expf.code 3).signExtend 64) 8
  e4 : Readable m (π.pc Img.Fn.expf.code 20 + 8 + (π.rel32 Img.Fn.expf.code 4).signExtend 64) 8
  e5 : Readable m (π.pc Img.Fn.expf.code 25 + 8 + (π.rel32 Img.Fn.expf.code 5).signExtend 64) 8
  e6 : Readable m (π.pc Img.Fn.expf.code 27 + 8 + (π.rel32 Img.Fn.expf.code 6).signExtend 64) 8
  table : ∀ i : BitVec 64, i.toNat < 32 →
    Readable m (π.pc Img.Fn.expf.code 10 + 7 + (π.rel32 Img.Fn.expf.code 2).signExtend 64 + (i <<< 3)) 8

structure Lookups (img : Image KernelData) (π : Placement) : Prop extends MathFlow.Lookups img π where
  exp : img.func "expf" = some (Img.Fn.expf.ir π)

def spec (img : Image KernelData) (π : Placement) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Scratch.Pre img.code (Reads π) 4 c ∧ Readable m (Scratch.address c 4) 4
  post := Scratch.post 4

variable {img : Image KernelData} {π : Placement} (look : Lookups img π)

private abbrev FrameAt (sym : Sym) (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v, Scratch.Ready img.code (Reads π) 4 c v → Readable c.mem (Scratch.address c 4) 4 →
    Blocks.Run img (Scratch.post 4 c) n ⟨sym, b, 0, ⟨v, body, c.mem⟩, []⟩

private theorem flowReady {c v w} (h : Scratch.Ready img.code (Reads π) 4 c v) (keep : Keep v w) :
    Scratch.Ready img.code (MathFlow.Reads π) 4 c w :=
  ⟨⟨h.ret, h.masks, h.coeffs.toReads, h.write, h.apart⟩, h.keep.trans keep⟩

namespace Exp
open Img.Fn.expf

include look

private theorem at10 : FrameAt (π := π) (img := img) "expf" 10 (b10 π) 2 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 10) (k := 2) (n := 0) (by decide : max 1 (counts 10).length ≤ 2)
  rw [Thread.blockStep_enter look.exp, b10_eval]
  try extract_lets
  simp only [h.returnable.1, h.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply Scratch.finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at8 : FrameAt (π := π) (img := img) "expf" 8 (b8 π) 2 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 8) (k := 2) (n := 0) (by decide : max 1 (counts 8).length ≤ 2)
  rw [Thread.blockStep_enter look.exp, b8_eval]
  try extract_lets
  simp only [h.mask, h.returnable.1, h.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply Scratch.finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at9 : FrameAt (π := π) (img := img) "expf" 9 (b9 π) 13 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 9) (k := 2) (n := 11) (by decide : max 1 (counts 9).length ≤ 2)
  rw [Thread.blockStep_enter look.exp, b9_eval]
  try extract_lets
  apply Blocks.tail (body := Img.Fn.__math_oflowf.b0 (placement π.sym "__math_oflowf")) look.overflow rfl
  refine MathFlow.Overflow.at0 look.toLookups c _ (flowReady h ?_) scratch
  scalar_keep_regs v

private theorem at2 : ∀ c v, Scratch.Ready img.code (Reads π) 4 c v → Readable c.mem (Scratch.address c 4) 4 →
      Readable c.mem (Value.get 64 v[2] + (Value.get 64 v[1] <<< 3)) 8 → Blocks.Run img (Scratch.post 4 c) 12 ⟨"expf",2,0,⟨v,b2 π,c.mem⟩,[]⟩ := by
  intro c v h scratch need
  apply Blocks.block look.exp (b := 2) (k := 12) (n := 0) (by decide : max 1 (counts 2).length ≤ 12)
  rw [Thread.blockStep_enter look.exp, b2_eval]
  try extract_lets
  simp only [h.coeffs.e5, h.coeffs.e6, h.mask, h.returnable.1, h.returnable.2, need, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply Scratch.finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at1 : FrameAt (π := π) (img := img) "expf" 1 (b1 π) 25 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 1) (k := 13) (n := 12) (by decide : max 1 (counts 1).length ≤ 13)
  rw [Thread.blockStep_enter look.exp, b1_eval]
  try extract_lets
  simp only [h.coeffs.e0, h.coeffs.e1, h.coeffs.e3, h.coeffs.e4, h.mask, ↓reduceIte]
  apply Blocks.go look.exp (body := b2 π) rfl
  apply at2 look
  · apply h.next
    scalar_keep_regs v
  · exact scratch
  · expose_names
    have index (x : BitVec 32) : (BitVec.setWidth 64 (x &&& 31)).toNat < 32 := by
      have bound : x.toNat &&& 31 ≤ 31 := Nat.and_le_right
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and, show (31 : BitVec 32).toNat = 31 from rfl]
      omega
    let bits := BitVec.setWidth 32 (movdSpec 64 64 fp₆)
    let i := BitVec.setWidth 64 (bits &&& 31)
    have cell := h.coeffs.table i (index bits)
    change Readable c.mem ((⟨64, _⟩ : Value).get 64 + ((⟨64, _⟩ : Value).get 64 <<< 3)) 8
    simp only [Value.get_mk64]
    exact cell

private theorem at7 : FrameAt (π := π) (img := img) "expf" 7 (b7 π) 13 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 7) (k := 2) (n := 11) (by decide : max 1 (counts 7).length ≤ 2)
  rw [Thread.blockStep_enter look.exp, b7_eval]
  try extract_lets
  apply Blocks.tail (body := Img.Fn.__math_uflowf.b0 (placement π.sym "__math_uflowf")) look.underflow rfl
  refine MathFlow.Underflow.at0 look.toLookups c _ (flowReady h ?_) scratch
  scalar_keep_regs v

private theorem at6 : FrameAt (π := π) (img := img) "expf" 6 (b6 π) 28 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 6) (k := 3) (n := 25) (by decide : max 1 (counts 6).length ≤ 3)
  rw [Thread.blockStep_enter look.exp, b6_eval]
  try extract_lets
  simp only [h.coeffs.e8, h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.exp (body := b1 π) rfl
    refine at1 look c _ (h.next ?_) scratch
    scalar_keep_regs v
  · apply Blocks.go look.exp (body := b7 π) rfl
    apply Blocks.Run.mono (n := 13) (bound := by decide)
    refine at7 look c _ (h.next ?_) scratch
    scalar_keep_regs v

private theorem at5 : FrameAt (π := π) (img := img) "expf" 5 (b5 π) 30 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 5) (k := 2) (n := 28) (by decide : max 1 (counts 5).length ≤ 2)
  rw [Thread.blockStep_enter look.exp, b5_eval]
  try extract_lets
  simp only [h.coeffs.e7, h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.exp (body := b9 π) rfl
    apply Blocks.Run.mono (n := 13) (bound := by decide)
    refine at9 look c _ (h.next ?_) scratch
    scalar_keep_regs v
  · apply Blocks.go look.exp (body := b6 π) rfl
    refine at6 look c _ (h.next ?_) scratch
    scalar_keep_regs v

private theorem at4 : FrameAt (π := π) (img := img) "expf" 4 (b4 π) 32 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 4) (k := 2) (n := 30) (by decide : max 1 (counts 4).length ≤ 2)
  rw [Thread.blockStep_enter look.exp, b4_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.exp (body := b8 π) rfl
    apply Blocks.Run.mono (n := 2) (bound := by decide)
    refine at8 look c _ (h.next ?_) scratch
    scalar_keep_regs v
  · apply Blocks.go look.exp (body := b5 π) rfl
    refine at5 look c _ (h.next ?_) scratch
    scalar_keep_regs v

private theorem at3 : FrameAt (π := π) (img := img) "expf" 3 (b3 π) 34 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 3) (k := 2) (n := 32) (by decide : max 1 (counts 3).length ≤ 2)
  rw [Thread.blockStep_enter look.exp, b3_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.exp (body := b10 π) rfl
    apply Blocks.Run.mono (n := 2) (bound := by decide)
    refine at10 look c _ (h.next ?_) scratch
    scalar_keep_regs v
  · apply Blocks.go look.exp (body := b4 π) rfl
    refine at4 look c _ (h.next ?_) scratch
    scalar_keep_regs v

private theorem at0 : FrameAt (π := π) (img := img) "expf" 0 (b0 π) 42 := by
  intro c v h scratch
  apply Blocks.block look.exp (b := 0) (k := 8) (n := 34) (by decide : max 1 (counts 0).length ≤ 8)
  rw [Thread.blockStep_enter look.exp, b0_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.exp (body := b3 π) rfl
    refine at3 look c _ (h.next ?_) scratch
    scalar_keep_regs v
  · apply Blocks.go look.exp (body := b1 π) rfl
    apply Blocks.Run.mono (n := 25) (bound := by decide)
    refine at1 look c _ (h.next ?_) scratch
    scalar_keep_regs v

end Exp

include look in
theorem within : SatisfiesWithin img "expf" (spec img π) (fun _ => 42) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, pre, scratch⟩
  obtain ⟨o, run, post⟩ := Exp.at0 look c c.args ⟨pre, Keep.refl _⟩ scratch
  refine ⟨_, o, ?_, run, post⟩
  rw [Thread.enterFn_of_func look.exp, Thread.enter_of_func look.exp]
  rfl

end ProvableZdr.Llama2c.Musl.Libm.Expf
