import ProvableZdr.Mallocng.Public.PromoteChoice
import ProvableZdr.Llama2c.Img.Evals195
import ProvableZdr.Llama2c.Img.Evals196

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)
open AllocSlot (saved)
namespace Promotion
set_option maxRecDepth 12000

private theorem baseUse {c sc v} (hp : HeapPre c c.call.args c.call.mem) (h : ClassRegs c sc v)
    (bx : word v 3 = BitVec.ofNat 64 sc) (idx : sc = baseClass (word c.call.args 7).toNat)
    (high : 4 ≤ sc) (low : sc < 32) (even : sc % 2 = 0) : Reaches c 33 14 Fn.__libc_malloc_impl.b14 v := by
  have ev := Fn.__libc_malloc_impl.b14_eval image.code (saved c.call) place___libc_malloc_impl v
  have ctx := h.context
  unfold word at ctx bx
  simp only [ctx,bx,usageReadable hp (show sc < 48 by omega),↓reduceIte] at ev
  have base : ChosenClass (word c.call.args 7).toNat sc := Or.inl idx
  have chosen : ChosenClass (word c.call.args 7).toNat (sc+1) := by
    subst sc
    exact Or.inr ⟨high,low,even,rfl⟩
  split at ev
  · apply advance (dest := Fn.__libc_malloc_impl.b18) ev rfl (fuel := 0) (by decide)
    exact finished (.slow sc _ base ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩)
  · apply advance (dest := Fn.__libc_malloc_impl.b15) ev rfl (fuel := 29) (by decide)
    exact candidate hp ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩ base chosen low even

private theorem parity {c sc v} (hp : HeapPre c c.call.args c.call.mem) (h : ClassRegs c sc v)
    (bx : word v 3 = BitVec.ofNat 64 sc) (idx : sc = baseClass (word c.call.args 7).toNat)
    (high : 4 ≤ sc) (low : sc < 32) : Reaches c 36 13 Fn.__libc_malloc_impl.b13 v := by
  have flags : ∀ i, i < 32 → (!(testFlags ((BitVec.ofNat 64 i).setWidth 8 &&& 1)).ZF.getD false) = decide (i % 2 ≠ 0) := by decide +kernel
  have ev := Fn.__libc_malloc_impl.b13_eval image.code (saved c.call) place___libc_malloc_impl v
  have dx := h.classArg
  unfold word at dx
  simp only [dx,flags _ low,decide_eq_true_eq] at ev
  split at ev
  · apply advance (dest := Fn.__libc_malloc_impl.b18) ev rfl (fuel := 0) (by decide)
    exact finished (.slow sc _ (.inl idx) ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩)
  · rename_i even
    apply advance (dest := Fn.__libc_malloc_impl.b14) ev rfl (fuel := 33) (by decide)
    exact baseUse hp ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩ bx idx high low (by omega)

private theorem skipSix {c sc v} (hp : HeapPre c c.call.args c.call.mem) (h : ClassRegs c sc v)
    (bx : word v 3 = BitVec.ofNat 64 sc) (idx : sc = baseClass (word c.call.args 7).toNat)
    (high : 4 ≤ sc) (low : sc < 32) : Reaches c 40 12 Fn.__libc_malloc_impl.b12 v := by
  have ev := Fn.__libc_malloc_impl.b12_eval image.code (saved c.call) place___libc_malloc_impl v
  split at ev
  · apply advance (dest := Fn.__libc_malloc_impl.b18) ev rfl (fuel := 0) (by decide)
    exact finished (.slow sc _ (.inl idx) ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩)
  · apply advance (dest := Fn.__libc_malloc_impl.b13) ev rfl (fuel := 36) (by decide)
    exact parity hp ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩ bx idx high low

private theorem upper {c sc v} (hp : HeapPre c c.call.args c.call.mem) (h : ClassRegs c sc v)
    (bx : word v 3 = BitVec.ofNat 64 sc) (idx : sc = baseClass (word c.call.args 7).toNat)
    (high : 4 ≤ sc) (small : sc < 48) : Reaches c 44 11 Fn.__libc_malloc_impl.b11 v := by
  have flags : ∀ i, i < 48 → let f := cmpSpec ((BitVec.ofNat 64 i).setWidth 32) 31
    (!(f.ZF || f.SF != f.OF)) = decide (31 < i) := by decide +kernel
  have ev := Fn.__libc_malloc_impl.b11_eval image.code (saved c.call) place___libc_malloc_impl v
  have dx := h.classArg
  unfold word at dx
  simp only [dx,flags _ small,decide_eq_true_eq] at ev
  split at ev
  · apply advance (dest := Fn.__libc_malloc_impl.b18) ev rfl (fuel := 0) (by decide)
    exact finished (.slow sc _ (.inl idx) ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩)
  · apply advance (dest := Fn.__libc_malloc_impl.b12) ev rfl (fuel := 40) (by decide)
    exact skipSix hp ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩ bx idx high (by omega)

private theorem tiny {c sc v} (h : ClassRegs c sc v) (ptr : word v 15 = 0)
    (idx : sc = baseClass (word c.call.args 7).toNat) : Reaches c 4 45 Fn.__libc_malloc_impl.b45 v := by
  have ev := Fn.__libc_malloc_impl.b45_eval image.code (saved c.call) place___libc_malloc_impl v
  unfold word at ptr
  simp only [ptr,Refine.testFlags_ZF,BitVec.and_self,beq_self_eq_true,↓reduceIte] at ev
  apply advance (dest := Fn.__libc_malloc_impl.b18) ev rfl (fuel := 0) (by decide)
  exact finished (.slow sc _ (.inl idx) ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩)

end Promotion
open Promotion

/-- When the base ring is empty, the optional adjacent-class search reaches either
the slow call or a verified head's availability-mask test within 64 instructions. -/
theorem promote : Promote := by
  intro c v hp n sc below _ h bx ptr
  have small := (ChosenClass.fits (n:=n) (sc:=sc) (.inl rfl) below).1
  have flags : ∀ i, i < 48 → let f := cmpSpec ((BitVec.ofNat 64 i).setWidth 32) 3
    (f.ZF || f.SF != f.OF) = decide (i ≤ 3) := by decide +kernel
  have ev := Fn.__libc_malloc_impl.b10_eval image.code (saved c.call) place___libc_malloc_impl v
  have dx := h.classArg
  unfold word at dx
  simp only [dx,flags _ small,decide_eq_true_eq] at ev
  change Reaches c 64 10 Fn.__libc_malloc_impl.b10 v
  split at ev
  · apply advance (dest := Fn.__libc_malloc_impl.b45) ev rfl (fuel := 4) (by decide)
    exact Promotion.tiny ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩ ptr rfl
  · apply advance (dest := Fn.__libc_malloc_impl.b11) ev rfl (fuel := 44) (by decide)
    exact Promotion.upper hp ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩ bx rfl (by omega) small

end ProvableZdr.Mallocng.Malloc.Public
