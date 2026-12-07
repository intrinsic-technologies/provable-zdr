import ProvableZdr.Llama2c.Img.Evals209
import ProvableZdr.Llama2c.Img.Evals210
import ProvableZdr.Llama2c.Img.Evals211
import ProvableZdr.Llama2c.Img.Evals212
import ProvableZdr.Llama2c.Img.Evals213
import ProvableZdr.Llama2c.Img.Evals214
import ProvableZdr.Llama2c.Img.Evals215
import ProvableZdr.Llama2c.Img.Evals412
import ProvableZdr.Llama2c.Musl.Libm.MathFlow

namespace ProvableZdr.Llama2c.Musl.Libm.Powf
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

set_option maxRecDepth 15000

/-- Readable polynomial constants, the 16 pairs of logarithm coefficients, and the 32 exponent entries. -/
structure Reads (π : Placement) (m : KernelData) : Prop extends MathFlow.Reads π m where
  p1 : Readable m (π.pc Img.Fn.powf.code 14 + 8 + (π.rel32 Img.Fn.powf.code 1).signExtend 64) 8
  p2 : Readable m (π.pc Img.Fn.powf.code 21 + 8 + (π.rel32 Img.Fn.powf.code 2).signExtend 64) 8
  p3 : Readable m (π.pc Img.Fn.powf.code 36 + 8 + (π.rel32 Img.Fn.powf.code 3).signExtend 64) 8
  p4 : Readable m (π.pc Img.Fn.powf.code 40 + 8 + (π.rel32 Img.Fn.powf.code 4).signExtend 64) 8
  p5 : Readable m (π.pc Img.Fn.powf.code 41 + 8 + (π.rel32 Img.Fn.powf.code 5).signExtend 64) 8
  p6 : Readable m (π.pc Img.Fn.powf.code 43 + 8 + (π.rel32 Img.Fn.powf.code 6).signExtend 64) 8
  p7 : Readable m (π.pc Img.Fn.powf.code 53 + 8 + (π.rel32 Img.Fn.powf.code 7).signExtend 64) 8
  p9 : Readable m (π.pc Img.Fn.powf.code 59 + 8 + (π.rel32 Img.Fn.powf.code 9).signExtend 64) 8
  p10 : Readable m (π.pc Img.Fn.powf.code 65 + 8 + (π.rel32 Img.Fn.powf.code 10).signExtend 64) 8
  p11 : Readable m (π.pc Img.Fn.powf.code 71 + 8 + (π.rel32 Img.Fn.powf.code 11).signExtend 64) 8
  p12 : Readable m (π.pc Img.Fn.powf.code 88 + 8 + (π.rel32 Img.Fn.powf.code 12).signExtend 64) 4
  p13 : Readable m (π.pc Img.Fn.powf.code 100 + 8 + (π.rel32 Img.Fn.powf.code 13).signExtend 64) 4
  p14 : Readable m (π.pc Img.Fn.powf.code 143 + 7 + (π.rel32 Img.Fn.powf.code 14).signExtend 64) 16
  p14Align : HMod.hMod (π.pc Img.Fn.powf.code 143 + 7 + (π.rel32 Img.Fn.powf.code 14).signExtend 64).toNat (16 : Nat) = 0
  p15 : Readable m (π.pc Img.Fn.powf.code 145 + 8 + (π.rel32 Img.Fn.powf.code 15).signExtend 64) 4
  p17 : Readable m (π.pc Img.Fn.powf.code 172 + 8 + (π.rel32 Img.Fn.powf.code 17).signExtend 64) 8
  p18 : Readable m (π.pc Img.Fn.powf.code 174 + 8 + (π.rel32 Img.Fn.powf.code 18).signExtend 64) 8
  p21 : Readable m (π.pc Img.Fn.powf.code 179 + 8 + (π.rel32 Img.Fn.powf.code 21).signExtend 64) 4
  logFirst : ∀ i : BitVec 64, i.toNat < 16 →
    Readable m ((i <<< 4) + (π.pc Img.Fn.powf.code 13 + 7 + (π.rel32 Img.Fn.powf.code 0).signExtend 64)) 8
  logSecond : ∀ i : BitVec 64, i.toNat < 16 →
    Readable m ((i <<< 4) + (π.pc Img.Fn.powf.code 13 + 7 + (π.rel32 Img.Fn.powf.code 0).signExtend 64) + 8) 8
  expTable : ∀ i : BitVec 64, i.toNat < 32 →
    Readable m (π.pc Img.Fn.powf.code 55 + 7 + (π.rel32 Img.Fn.powf.code 8).signExtend 64 + (i <<< 3)) 8

structure Lookups (img : Image KernelData) (π : Placement) : Prop extends MathFlow.Lookups img π where
  invalid : img.func "__math_invalidf" = some (Img.Fn.__math_invalidf.ir (placement π.sym "__math_invalidf"))
  pow : img.func "powf" = some (Img.Fn.powf.ir π)

/-- The reciprocal path spills four bytes at RSP − 12. The overflow helpers use RSP − 4. -/
def footprint (c : Call) : List Range := [(Scratch.address c 4, 4), (c.rsp - 12, 4)]

def post (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ KeptBytes c.mem o.store (footprint c) ∧ MxcsrMasked o.values

structure Pre (code : CodeMap) (π : Placement) (c : Call) : Prop extends Scratch.Pre code (Reads π) 4 c where
  readHelper : Readable c.mem (Scratch.address c 4) 4
  readDeep : Readable c.mem (c.rsp - 12) 4
  writeDeep : Writable code c.mem (c.rsp - 12) 4
  apartDeep : Apart c.mem c.rsp 8 (c.rsp - 12) 4

def spec (img : Image KernelData) (π : Placement) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Pre img.code π c
  post := post

private structure Ready (code : CodeMap) (π : Placement) (c : Call) (v : Regs) : Prop extends toEntry : Pre code π c where
  keep : Keep c.args v

private theorem Ready.next {code π c v w} (h : Ready code π c v) (pres : Keep v w) :
    Ready code π c w := ⟨h.toEntry, h.keep.trans pres⟩

private theorem Ready.scalar {code π c v} (h : Ready code π c v) : Scratch.Ready code (Reads π) 4 c v :=
  ⟨h.toEntry.toPre, h.keep⟩

variable {img : Image KernelData} {π : Placement} (look : Lookups img π)

private theorem Ready.flow {c v w} (h : Ready img.code π c v) (pres : Keep v w) :
    Scratch.Ready img.code (MathFlow.Reads π) 4 c w :=
  ⟨⟨h.ret, h.masks, h.coeffs.toReads, h.write, h.apart⟩, h.keep.trans pres⟩

private theorem widen {c n t} (h : Blocks.Run img (Scratch.post 4 c) n t) :
    Blocks.Run img (post c) n t := by
  obtain ⟨o, run, abi, frame, mask⟩ := h
  exact ⟨o, run, abi, frame.trans (KeptBytes.refl o.store [(c.rsp - 12, 4)]), mask⟩

private theorem finish {code π c v} (h : Ready code π c v) {o : CFG.Output Value KernelData Reg.count}
    (frame : KeptBytes c.mem o.store (footprint c))
    (htag : o.tag = some ⟨64, memLoad c.mem (Value.get 64 v[4]) 64⟩)
    (h4 : Value.get 64 o.values[4] = Value.get 64 v[4] + 8)
    (h3 : o.values[3] = v[3]) (h5 : o.values[5] = v[5]) (h12 : o.values[12] = v[12])
    (h13 : o.values[13] = v[13]) (h14 : o.values[14] = v[14]) (h15 : o.values[15] = v[15])
    (ctrl : savedControls o.values = savedControls v) : post c o := by
  have abi : c.Returns o := (leaf_returns (o := {o with store := c.mem}) h.keep rfl htag h4
    h3 h5 h12 h13 h14 h15 ctrl).1
  exact ⟨abi, frame, abi.2.2.masked h.masks⟩

private theorem maskedIndex (x k : BitVec 32) :
    (BitVec.setWidth 64 (x &&& k)).toNat ≤ k.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and]
  exact Nat.le_trans (Nat.mod_le ..) Nat.and_le_right

private abbrev FrameAt (sym : Sym) (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v, Ready img.code π c v → Blocks.Run img (post c) n ⟨sym, b, 0, ⟨v, body, c.mem⟩, []⟩

namespace Invalid
open Img.Fn.__math_invalidf

include look

private theorem at0 : FrameAt (π := π) (img := img) "__math_invalidf" 0 (b0 (placement π.sym "__math_invalidf")) 3 := by
  intro c v h
  apply Blocks.block look.invalid (b := 0) (k := 3) (n := 0) (by decide : max 1 (counts 0).length ≤ 3)
  rw [Thread.blockStep_enter look.invalid, b0_eval]
  try extract_lets
  simp only [h.scalar.mask, h.scalar.returnable.1, h.scalar.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

end Invalid

namespace Pow
open Img.Fn.powf

include look

private theorem at40 : FrameAt (π := π) (img := img) "powf" 40 (b40 π) 2 := by
  intro c v h
  apply Blocks.block look.pow (b := 40) (k := 2) (n := 0) (by decide : max 1 (counts 40).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b40_eval]
  try extract_lets
  simp only [h.coeffs.p21, h.scalar.returnable.1, h.scalar.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at21 : FrameAt (π := π) (img := img) "powf" 21 (b21 π) 2 := by
  intro c v h
  apply Blocks.block look.pow (b := 21) (k := 2) (n := 0) (by decide : max 1 (counts 21).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b21_eval]
  try extract_lets
  simp only [h.scalar.mask, h.scalar.returnable.1, h.scalar.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at24 : FrameAt (π := π) (img := img) "powf" 24 (b24 π) 1 := by
  intro c v h
  apply Blocks.block look.pow (b := 24) (k := 1) (n := 0) (by decide : max 1 (counts 24).length ≤ 1)
  rw [Thread.blockStep_enter look.pow, b24_eval]
  try extract_lets
  simp only [h.scalar.returnable.1, h.scalar.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at17 : FrameAt (π := π) (img := img) "powf" 17 (b17 π) 3 := by
  intro c v h
  apply Blocks.block look.pow (b := 17) (k := 3) (n := 0) (by decide : max 1 (counts 17).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b17_eval]
  try extract_lets
  simp only [h.scalar.mask, h.scalar.returnable.1, h.scalar.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at16 : FrameAt (π := π) (img := img) "powf" 16 (b16 π) 10 := by
  intro c v h
  apply Blocks.block look.pow (b := 16) (k := 7) (n := 3) (by decide : max 1 (counts 16).length ≤ 7)
  rw [Thread.blockStep_enter look.pow, b16_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b24 π) rfl
    apply Blocks.Run.mono (n := 1) (bound := by decide)
    refine at24 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b17 π) rfl
    refine at17 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at15 : FrameAt (π := π) (img := img) "powf" 15 (b15 π) 13 := by
  intro c v h
  apply Blocks.block look.pow (b := 15) (k := 3) (n := 10) (by decide : max 1 (counts 15).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b15_eval]
  try extract_lets
  simp only [h.coeffs.p13, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b24 π) rfl
    apply Blocks.Run.mono (n := 1) (bound := by decide)
    refine at24 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b16 π) rfl
    refine at16 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at14 : FrameAt (π := π) (img := img) "powf" 14 (b14 π) 15 := by
  intro c v h
  apply Blocks.block look.pow (b := 14) (k := 2) (n := 13) (by decide : max 1 (counts 14).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b14_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b21 π) rfl
    apply Blocks.Run.mono (n := 2) (bound := by decide)
    refine at21 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b15 π) rfl
    refine at15 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at13 : FrameAt (π := π) (img := img) "powf" 13 (b13 π) 18 := by
  intro c v h
  apply Blocks.block look.pow (b := 13) (k := 3) (n := 15) (by decide : max 1 (counts 13).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b13_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b21 π) rfl
    apply Blocks.Run.mono (n := 2) (bound := by decide)
    refine at21 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b14 π) rfl
    refine at14 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at12 : FrameAt (π := π) (img := img) "powf" 12 (b12 π) 20 := by
  intro c v h
  apply Blocks.block look.pow (b := 12) (k := 2) (n := 18) (by decide : max 1 (counts 12).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b12_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b40 π) rfl
    apply Blocks.Run.mono (n := 2) (bound := by decide)
    refine at40 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b13 π) rfl
    refine at13 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at29 : FrameAt (π := π) (img := img) "powf" 29 (b29 π) 5 := by
  intro c v h
  apply Blocks.block look.pow (b := 29) (k := 5) (n := 0) (by decide : max 1 (counts 29).length ≤ 5)
  rw [Thread.blockStep_enter look.pow, b29_eval]
  have slot : Value.get 64 v[4] - 12 = c.rsp - 12 := by rw [h.keep.2.1]; rfl
  have load (x : BitVec 32) : memLoad (memStore c.mem (c.rsp - 12) x) (Value.get 64 v[4]) 64 =
      memLoad c.mem (Value.get 64 v[4]) 64 := by
    rw [h.keep.2.1]
    exact memLoad_memStore_apart_kernel c.mem x h.ret.1.1 h.apartDeep
  simp only [h.coeffs.p15, h.scalar.mask, slot, h.writeDeep, readable_memStore_iff, h.readDeep, load, h.scalar.returnable.1, h.scalar.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply finish h
  · exact (KeptBytes.refl c.mem [(Scratch.address c 4, 4)]).trans (KeptBytes.store ..)
  all_goals first | rfl | scalar_controls v

private theorem at23 : FrameAt (π := π) (img := img) "powf" 23 (b23 π) 7 := by
  intro c v h
  apply Blocks.block look.pow (b := 23) (k := 2) (n := 5) (by decide : max 1 (counts 23).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b23_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b29 π) rfl
    refine at29 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b24 π) rfl
    apply Blocks.Run.mono (n := 1) (bound := by decide)
    refine at24 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at28 : FrameAt (π := π) (img := img) "powf" 28 (b28 π) 9 := by
  intro c v h
  apply Blocks.block look.pow (b := 28) (k := 2) (n := 7) (by decide : max 1 (counts 28).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b28_eval]
  try extract_lets
  simp only [h.coeffs.p14, h.coeffs.p14Align, and_self, ↓reduceIte]
  apply Blocks.go look.pow (body := b23 π) rfl
  refine at23 look c _ (h.next ?_)
  scalar_keep_regs v

private theorem at27 : FrameAt (π := π) (img := img) "powf" 27 (b27 π) 11 := by
  intro c v h
  apply Blocks.block look.pow (b := 27) (k := 2) (n := 9) (by decide : max 1 (counts 27).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b27_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b23 π) rfl
    apply Blocks.Run.mono (n := 7) (bound := by decide)
    refine at23 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b28 π) rfl
    refine at28 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at26 : FrameAt (π := π) (img := img) "powf" 26 (b26 π) 18 := by
  intro c v h
  apply Blocks.block look.pow (b := 26) (k := 7) (n := 11) (by decide : max 1 (counts 26).length ≤ 7)
  rw [Thread.blockStep_enter look.pow, b26_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b23 π) rfl
    apply Blocks.Run.mono (n := 7) (bound := by decide)
    refine at23 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b27 π) rfl
    refine at27 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at25 : FrameAt (π := π) (img := img) "powf" 25 (b25 π) 24 := by
  intro c v h
  apply Blocks.block look.pow (b := 25) (k := 6) (n := 18) (by decide : max 1 (counts 25).length ≤ 6)
  rw [Thread.blockStep_enter look.pow, b25_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b23 π) rfl
    apply Blocks.Run.mono (n := 7) (bound := by decide)
    refine at23 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b26 π) rfl
    refine at26 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at22 : FrameAt (π := π) (img := img) "powf" 22 (b22 π) 27 := by
  intro c v h
  apply Blocks.block look.pow (b := 22) (k := 3) (n := 24) (by decide : max 1 (counts 22).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b22_eval]
  try extract_lets
  simp only [h.scalar.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b25 π) rfl
    refine at25 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b23 π) rfl
    apply Blocks.Run.mono (n := 7) (bound := by decide)
    refine at23 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at35 : FrameAt (π := π) (img := img) "powf" 35 (b35 π) 4 := by
  intro c v h
  apply Blocks.block look.pow (b := 35) (k := 1) (n := 3) (by decide : max 1 (counts 35).length ≤ 1)
  rw [Thread.blockStep_enter look.pow, b35_eval]
  try extract_lets
  apply Blocks.tail (body := Img.Fn.__math_invalidf.b0 (placement π.sym "__math_invalidf")) look.invalid rfl
  refine Invalid.at0 look c _ (h.next ?_)
  scalar_keep_regs v

private theorem at39 : FrameAt (π := π) (img := img) "powf" 39 (b39 π) 12 := by
  intro c v h
  apply Blocks.block look.pow (b := 39) (k := 1) (n := 11) (by decide : max 1 (counts 39).length ≤ 1)
  rw [Thread.blockStep_enter look.pow, b39_eval]
  try extract_lets
  apply Blocks.tail (body := Img.Fn.__math_oflowf.b0 (placement π.sym "__math_oflowf")) look.overflow rfl
  apply widen
  refine MathFlow.Overflow.at0 look.toLookups c _ (h.flow ?_) h.readHelper
  scalar_keep_regs v

private theorem at6 : ∀ c v, Ready img.code π c v → Readable c.mem (Value.get 64 v[2] + (Value.get 64 v[1] <<< 3)) 8 →
      Blocks.Run img (post c) 12 ⟨"powf",6,0,⟨v,b6 π,c.mem⟩,[]⟩ := by
  intro c v h need
  apply Blocks.block look.pow (b := 6) (k := 12) (n := 0) (by decide : max 1 (counts 6).length ≤ 12)
  rw [Thread.blockStep_enter look.pow, b6_eval]
  try extract_lets
  simp only [h.coeffs.p11, h.scalar.mask, h.scalar.returnable.1, h.scalar.returnable.2, need, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at5 : FrameAt (π := π) (img := img) "powf" 5 (b5 π) 25 := by
  intro c v h
  apply Blocks.block look.pow (b := 5) (k := 13) (n := 12) (by decide : max 1 (counts 5).length ≤ 13)
  rw [Thread.blockStep_enter look.pow, b5_eval]
  try extract_lets
  simp only [h.coeffs.p7, h.coeffs.p9, h.coeffs.p10, h.scalar.mask, ↓reduceIte]
  apply Blocks.go look.pow (body := b6 π) rfl
  refine at6 look c _ (h.next ?_) ?_
  · scalar_keep_regs v
  · expose_names
    let bits := (BitVec.setWidth 32 (movdSpec 64 64 fp₃))
    let i := BitVec.setWidth 64 (bits &&& 31)
    have cell := h.coeffs.expTable i (Nat.lt_of_le_of_lt (maskedIndex bits 31) (by decide))
    change Readable c.mem ((⟨64, _⟩ : Value).get 64 + ((⟨64, _⟩ : Value).get 64 <<< 3)) 8
    simp only [Value.get_mk64]
    exact cell

private theorem at38 : FrameAt (π := π) (img := img) "powf" 38 (b38 π) 12 := by
  intro c v h
  apply Blocks.block look.pow (b := 38) (k := 1) (n := 11) (by decide : max 1 (counts 38).length ≤ 1)
  rw [Thread.blockStep_enter look.pow, b38_eval]
  try extract_lets
  apply Blocks.tail (body := Img.Fn.__math_uflowf.b0 (placement π.sym "__math_uflowf")) look.underflow rfl
  apply widen
  refine MathFlow.Underflow.at0 look.toLookups c _ (h.flow ?_) h.readHelper
  scalar_keep_regs v

private theorem at37 : FrameAt (π := π) (img := img) "powf" 37 (b37 π) 28 := by
  intro c v h
  apply Blocks.block look.pow (b := 37) (k := 3) (n := 25) (by decide : max 1 (counts 37).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b37_eval]
  try extract_lets
  simp only [h.coeffs.p18, h.scalar.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b5 π) rfl
    refine at5 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b38 π) rfl
    apply Blocks.Run.mono (n := 12) (bound := by decide)
    refine at38 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at36 : FrameAt (π := π) (img := img) "powf" 36 (b36 π) 30 := by
  intro c v h
  apply Blocks.block look.pow (b := 36) (k := 2) (n := 28) (by decide : max 1 (counts 36).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b36_eval]
  try extract_lets
  simp only [h.coeffs.p17, h.scalar.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b39 π) rfl
    apply Blocks.Run.mono (n := 12) (bound := by decide)
    refine at39 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b37 π) rfl
    refine at37 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at4 : FrameAt (π := π) (img := img) "powf" 4 (b4 π) 44 := by
  intro c v h
  apply Blocks.block look.pow (b := 4) (k := 14) (n := 30) (by decide : max 1 (counts 4).length ≤ 14)
  rw [Thread.blockStep_enter look.pow, b4_eval]
  try extract_lets
  simp only [h.coeffs.p4, h.coeffs.p5, h.coeffs.p6, h.scalar.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b36 π) rfl
    refine at36 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b5 π) rfl
    apply Blocks.Run.mono (n := 25) (bound := by decide)
    refine at5 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at3 : ∀ c v, Ready img.code π c v → (Readable c.mem ((Value.get 64 v[1] <<< 4) + Value.get 64 v[6]) 8 ∧
      Readable c.mem ((Value.get 64 v[1] <<< 4) + Value.get 64 v[6] + 8) 8) →
      Blocks.Run img (post c) 58 ⟨"powf",3,0,⟨v,b3 π,c.mem⟩,[]⟩ := by
  intro c v h need
  apply Blocks.block look.pow (b := 3) (k := 14) (n := 44) (by decide : max 1 (counts 3).length ≤ 14)
  rw [Thread.blockStep_enter look.pow, b3_eval]
  try extract_lets
  simp only [h.coeffs.p3, h.scalar.mask, need.1, need.2, ↓reduceIte]
  apply Blocks.go look.pow (body := b4 π) rfl
  refine at4 look c _ (h.next ?_)
  scalar_keep_regs v

private theorem at2 : FrameAt (π := π) (img := img) "powf" 2 (b2 π) 72 := by
  intro c v h
  apply Blocks.block look.pow (b := 2) (k := 14) (n := 58) (by decide : max 1 (counts 2).length ≤ 14)
  rw [Thread.blockStep_enter look.pow, b2_eval]
  try extract_lets
  simp only [h.coeffs.p1, h.coeffs.p2, h.scalar.mask, ↓reduceIte]
  apply Blocks.go look.pow (body := b3 π) rfl
  refine at3 look c _ (h.next ?_) ⟨?_, ?_⟩
  · scalar_keep_regs v
  · expose_names
    let bits := (BitVec.setWidth 32 (Value.get 64 v[0] - 1060306944) >>> 19)
    let i := BitVec.setWidth 64 (bits &&& 15)
    have cell := h.coeffs.logFirst i (Nat.lt_of_le_of_lt (maskedIndex bits 15) (by decide))
    change Readable c.mem (((⟨64, _⟩ : Value).get 64 <<< 4) + (⟨64, _⟩ : Value).get 64) 8
    simp only [Value.get_mk64]
    exact cell
  · expose_names
    let bits := (BitVec.setWidth 32 (Value.get 64 v[0] - 1060306944) >>> 19)
    let i := BitVec.setWidth 64 (bits &&& 15)
    have cell := h.coeffs.logSecond i (Nat.lt_of_le_of_lt (maskedIndex bits 15) (by decide))
    change Readable c.mem (((⟨64, _⟩ : Value).get 64 <<< 4) + (⟨64, _⟩ : Value).get 64 + 8) 8
    simp only [Value.get_mk64]
    exact cell

private theorem at11 : FrameAt (π := π) (img := img) "powf" 11 (b11 π) 77 := by
  intro c v h
  apply Blocks.block look.pow (b := 11) (k := 5) (n := 72) (by decide : max 1 (counts 11).length ≤ 5)
  rw [Thread.blockStep_enter look.pow, b11_eval]
  try extract_lets
  simp only [h.coeffs.p12, h.scalar.mask, ↓reduceIte]
  apply Blocks.go look.pow (body := b2 π) rfl
  refine at2 look c _ (h.next ?_)
  scalar_keep_regs v

private theorem at10 : FrameAt (π := π) (img := img) "powf" 10 (b10 π) 79 := by
  intro c v h
  apply Blocks.block look.pow (b := 10) (k := 2) (n := 77) (by decide : max 1 (counts 10).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b10_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b2 π) rfl
    apply Blocks.Run.mono (n := 72) (bound := by decide)
    refine at2 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b11 π) rfl
    refine at11 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at34 : FrameAt (π := π) (img := img) "powf" 34 (b34 π) 81 := by
  intro c v h
  apply Blocks.block look.pow (b := 34) (k := 2) (n := 79) (by decide : max 1 (counts 34).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b34_eval]
  try extract_lets
  apply Blocks.go look.pow (body := b10 π) rfl
  refine at10 look c _ (h.next ?_)
  scalar_keep_regs v

private theorem at33 : FrameAt (π := π) (img := img) "powf" 33 (b33 π) 86 := by
  intro c v h
  apply Blocks.block look.pow (b := 33) (k := 5) (n := 81) (by decide : max 1 (counts 33).length ≤ 5)
  rw [Thread.blockStep_enter look.pow, b33_eval]
  try extract_lets
  apply Blocks.go look.pow (body := b34 π) rfl
  refine at34 look c _ (h.next ?_)
  scalar_keep_regs v

private theorem at32 : FrameAt (π := π) (img := img) "powf" 32 (b32 π) 94 := by
  intro c v h
  apply Blocks.block look.pow (b := 32) (k := 8) (n := 86) (by decide : max 1 (counts 32).length ≤ 8)
  rw [Thread.blockStep_enter look.pow, b32_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b35 π) rfl
    apply Blocks.Run.mono (n := 4) (bound := by decide)
    refine at35 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b33 π) rfl
    refine at33 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at31 : FrameAt (π := π) (img := img) "powf" 31 (b31 π) 96 := by
  intro c v h
  apply Blocks.block look.pow (b := 31) (k := 2) (n := 94) (by decide : max 1 (counts 31).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b31_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b34 π) rfl
    apply Blocks.Run.mono (n := 81) (bound := by decide)
    refine at34 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b32 π) rfl
    refine at32 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at30 : FrameAt (π := π) (img := img) "powf" 30 (b30 π) 101 := by
  intro c v h
  apply Blocks.block look.pow (b := 30) (k := 5) (n := 96) (by decide : max 1 (counts 30).length ≤ 5)
  rw [Thread.blockStep_enter look.pow, b30_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b35 π) rfl
    apply Blocks.Run.mono (n := 4) (bound := by decide)
    refine at35 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b31 π) rfl
    refine at31 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at9 : FrameAt (π := π) (img := img) "powf" 9 (b9 π) 104 := by
  intro c v h
  apply Blocks.block look.pow (b := 9) (k := 3) (n := 101) (by decide : max 1 (counts 9).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b9_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b30 π) rfl
    refine at30 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b10 π) rfl
    apply Blocks.Run.mono (n := 79) (bound := by decide)
    refine at10 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at8 : FrameAt (π := π) (img := img) "powf" 8 (b8 π) 107 := by
  intro c v h
  apply Blocks.block look.pow (b := 8) (k := 3) (n := 104) (by decide : max 1 (counts 8).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b8_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b22 π) rfl
    apply Blocks.Run.mono (n := 27) (bound := by decide)
    refine at22 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b9 π) rfl
    refine at9 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at7 : FrameAt (π := π) (img := img) "powf" 7 (b7 π) 109 := by
  intro c v h
  apply Blocks.block look.pow (b := 7) (k := 2) (n := 107) (by decide : max 1 (counts 7).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b7_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b12 π) rfl
    apply Blocks.Run.mono (n := 20) (bound := by decide)
    refine at12 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b8 π) rfl
    refine at8 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at20 : FrameAt (π := π) (img := img) "powf" 20 (b20 π) 13 := by
  intro c v h
  apply Blocks.block look.pow (b := 20) (k := 3) (n := 10) (by decide : max 1 (counts 20).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b20_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b16 π) rfl
    refine at16 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b21 π) rfl
    apply Blocks.Run.mono (n := 2) (bound := by decide)
    refine at21 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at19 : FrameAt (π := π) (img := img) "powf" 19 (b19 π) 15 := by
  intro c v h
  apply Blocks.block look.pow (b := 19) (k := 2) (n := 13) (by decide : max 1 (counts 19).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b19_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b40 π) rfl
    apply Blocks.Run.mono (n := 2) (bound := by decide)
    refine at40 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b20 π) rfl
    refine at20 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at18 : FrameAt (π := π) (img := img) "powf" 18 (b18 π) 17 := by
  intro c v h
  apply Blocks.block look.pow (b := 18) (k := 2) (n := 15) (by decide : max 1 (counts 18).length ≤ 2)
  rw [Thread.blockStep_enter look.pow, b18_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b40 π) rfl
    apply Blocks.Run.mono (n := 2) (bound := by decide)
    refine at40 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b19 π) rfl
    refine at19 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at1 : FrameAt (π := π) (img := img) "powf" 1 (b1 π) 75 := by
  intro c v h
  apply Blocks.block look.pow (b := 1) (k := 3) (n := 72) (by decide : max 1 (counts 1).length ≤ 3)
  rw [Thread.blockStep_enter look.pow, b1_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b18 π) rfl
    apply Blocks.Run.mono (n := 17) (bound := by decide)
    refine at18 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b2 π) rfl
    refine at2 look c _ (h.next ?_)
    scalar_keep_regs v

private theorem at0 : FrameAt (π := π) (img := img) "powf" 0 (b0 π) 117 := by
  intro c v h
  apply Blocks.block look.pow (b := 0) (k := 8) (n := 109) (by decide : max 1 (counts 0).length ≤ 8)
  rw [Thread.blockStep_enter look.pow, b0_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.pow (body := b7 π) rfl
    refine at7 look c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go look.pow (body := b1 π) rfl
    apply Blocks.Run.mono (n := 75) (bound := by decide)
    refine at1 look c _ (h.next ?_)
    scalar_keep_regs v

end Pow

include look in
theorem within : SatisfiesWithin img "powf" (spec img π) (fun _ => 117) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, pre⟩
  obtain ⟨o, run, result⟩ := Pow.at0 look c c.args ⟨pre, Keep.refl _⟩
  refine ⟨_, o, ?_, run, result⟩
  rw [Thread.enterFn_of_func look.pow, Thread.enter_of_func look.pow]
  rfl

end ProvableZdr.Llama2c.Musl.Libm.Powf
