import ProvableZdr.Mallocng.Public.Dispatch
import ProvableZdr.Llama2c.Img.Evals199
import ProvableZdr.Llama2c.Img.Evals200

namespace ProvableZdr.Mallocng.Malloc.Public.Promotion
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)
open AllocSlot (saved)
set_option maxRecDepth 12000

/-- A bounded path from the empty-head tests to the call or a known group's mask test. -/
def Reaches (c : HeapCall) (budget b : Nat) (body : Placement → Body KernelData) (v : Regs) : Prop :=
  ∃ t, StepsLe image budget (blk b body v (saved c.call) []) t ∧ ClassSite c t

theorem finished {c b body v} (site : ClassSite c (blk b body v (saved c.call) [])) : Reaches c 0 b body v :=
  ⟨_, StepsLe.refl _ _, site⟩

theorem advance {c b body v d dest w budget fuel}
    (ev : (body place___libc_malloc_impl).eval (dialect image.code) v (saved c.call) = .jump ⟨.local d,w,saved c.call⟩)
    (found : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks d = some (dest place___libc_malloc_impl))
    (bound : max 1 ((Fn.__libc_malloc_impl.ir place___libc_malloc_impl).counts b).length + fuel ≤ budget)
    (next : Reaches c fuel d dest w) : Reaches c budget b body v := by
  obtain ⟨t, tail, site⟩ := next
  have step : (blk b body v (saved c.call) []).blockStep image = .next (blk d dest w (saved c.call) []) := by
    rw [Thread.blockStep_enter func_malloc, ev]
    exact classLocal found _ _ _ _
  exact ⟨t, ((StepsLe.blockAt func_malloc step (Nat.le_refl _)).trans tail).mono bound, site⟩

structure HeadRegs (c : HeapCall) (sc : Nat) (g : Meta) (v : Regs) : Prop extends ClassRegs c sc v where
  alternate : word v 6 = BitVec.ofNat 64 g.sc
  ptr : word v 15 = g.addr

structure Head (c : HeapCall) (sc : Nat) (g : Meta) : Prop where
  member : g ∈ c.H.metas
  base : ChosenClass (word c.call.args 7).toNat sc
  chosen : ChosenClass (word c.call.args 7).toNat g.sc
  small : g.sc < 48
  facts : MetaFacts (saved c.call) g

/-- A class register zero-extended from its low 32 bits still represents its table index. -/
theorem classExtend : ∀ sc, sc < 48 → ((BitVec.ofNat 64 sc).setWidth 32).setWidth 64 = BitVec.ofNat 64 sc := by decide

theorem selectHead {c sc g v} (h : HeadRegs c sc g v) (head : Head c sc g) :
    Reaches c 4 52 Fn.__libc_malloc_impl.b52 v := by
  have ev := Fn.__libc_malloc_impl.b52_eval image.code (saved c.call) place___libc_malloc_impl v
  apply advance (dest := Fn.__libc_malloc_impl.b46) (fuel := 0) ev rfl (by decide)
  apply finished
  refine ClassSite.head g _ head.member head.chosen ?regs ?pointer
  case pointer => exact h.ptr
  refine ⟨⟨h.req, h.sp, h.ctl, h.df⟩, h.lock, h.context, ?_⟩
  change (((word v 6).setWidth 32).setWidth 64).setWidth 64 = _
  rw [BitVec.setWidth_eq, h.alternate, classExtend _ head.small]

theorem usageTest {c sc g v} (h : HeadRegs c sc g v) (head : Head c sc g) :
    Reaches c 8 17 Fn.__libc_malloc_impl.b17 v := by
  have ev := Fn.__libc_malloc_impl.b17_eval image.code (saved c.call) place___libc_malloc_impl v
  split at ev
  · apply advance (dest := Fn.__libc_malloc_impl.b52) ev rfl (fuel := 4) (by decide)
    apply selectHead _ head
    exact ⟨⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩,h.alternate,h.ptr⟩
  · apply advance (dest := Fn.__libc_malloc_impl.b18) ev rfl (fuel := 0) (by decide)
    exact finished (.slow sc _ head.base ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩)

private theorem addUsage {c sc g v} (h : HeadRegs c sc g v) (head : Head c sc g) :
    Reaches c 12 43 Fn.__libc_malloc_impl.b43 v := by
  have ev := Fn.__libc_malloc_impl.b43_eval image.code (saved c.call) place___libc_malloc_impl v
  apply advance (dest := Fn.__libc_malloc_impl.b17) ev rfl (fuel := 8) (by decide)
  apply usageTest _ head
  exact ⟨⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩,h.alternate,h.ptr⟩

private theorem readFreed {c sc g v} (h : HeadRegs c sc g v) (head : Head c sc g) :
    Reaches c 16 42 Fn.__libc_malloc_impl.b42 v := by
  have ev := Fn.__libc_malloc_impl.b42_eval image.code (saved c.call) place___libc_malloc_impl v
  have ptr := h.ptr
  unfold word at ptr
  simp only [ptr, head.facts.freed.1, ↓reduceIte] at ev
  split at ev
  · apply advance (dest := Fn.__libc_malloc_impl.b17) ev rfl (fuel := 8) (by decide)
    apply usageTest _ head
    exact ⟨⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩,h.alternate,h.ptr⟩
  · apply advance (dest := Fn.__libc_malloc_impl.b43) ev rfl (fuel := 12) (by decide)
    apply addUsage _ head
    exact ⟨⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩,h.alternate,h.ptr⟩

theorem readAvailable {c sc g v} (h : HeadRegs c sc g v) (head : Head c sc g) :
    Reaches c 20 16 Fn.__libc_malloc_impl.b16 v := by
  have ev := Fn.__libc_malloc_impl.b16_eval image.code (saved c.call) place___libc_malloc_impl v
  have ptr := h.ptr
  unfold word at ptr
  simp only [ptr, head.facts.avail.1, ↓reduceIte] at ev
  split at ev
  · apply advance (dest := Fn.__libc_malloc_impl.b42) ev rfl (fuel := 16) (by decide)
    apply readFreed _ head
    exact ⟨⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩,h.alternate,h.ptr⟩
  · apply advance (dest := Fn.__libc_malloc_impl.b17) ev rfl (fuel := 8) (by decide)
    apply usageTest _ head
    exact ⟨⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩,h.alternate,h.ptr⟩

end ProvableZdr.Mallocng.Malloc.Public.Promotion
