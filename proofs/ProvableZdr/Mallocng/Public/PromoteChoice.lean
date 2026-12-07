import ProvableZdr.Mallocng.Public.PromoteTail

namespace ProvableZdr.Mallocng.Malloc.Public.Promotion
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)
open AllocSlot (saved)
set_option maxRecDepth 12000

private theorem emptyCandidate {c sc v} (h : ClassRegs c sc v) (alt : word v 6 = BitVec.ofNat 64 (sc+1))
    (base : ChosenClass (word c.call.args 7).toNat sc) (chosen : ChosenClass (word c.call.args 7).toNat (sc+1))
    (small : sc+1 < 48) : Reaches c 5 44 Fn.__libc_malloc_impl.b44 v := by
  have ev := Fn.__libc_malloc_impl.b44_eval image.code (saved c.call) place___libc_malloc_impl v
  apply advance (dest := Fn.__libc_malloc_impl.b18) (fuel := 0) ev rfl (by decide)
  let flags := cmpSpec (word v 1 + 3) 12
  by_cases useAlt : (flags.CF || flags.ZF) = true
  · apply finished (.slow (sc+1) _ chosen _)
    refine ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,?_⟩
    change ((if (flags.CF || flags.ZF) = true then (word v 6).setWidth 32 else (word v 2).setWidth 32).setWidth 64).setWidth 64 = _
    rw [ite_eq_left useAlt,BitVec.setWidth_eq,alt,classExtend _ small]
  · apply finished (.slow sc _ base _)
    refine ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,?_⟩
    change ((if (flags.CF || flags.ZF) = true then (word v 6).setWidth 32 else (word v 2).setWidth 32).setWidth 64).setWidth 64 = _
    rw [ite_eq_right useAlt,BitVec.setWidth_eq,h.classArg,classExtend _ (by omega)]

theorem usageReadable {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) {sc : Nat} (small : sc < 48) :
    Readable (saved c.call) (ctxAddr + (BitVec.ofNat 64 sc <<< 3) + 464) 8 := by
  have inside : ∀ i, i < 48 → let a := ctxAddr + (BitVec.ofNat 64 i <<< 3) + 464
    ctxAddr.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ ctxAddr.toNat + ctxSize := by decide +kernel
  exact (saved_inv hp).2.1.ctxRW.1.sub (inside sc small).1 (inside sc small).2

theorem candidate {c sc v} (hp : HeapPre c c.call.args c.call.mem) (h : ClassRegs c sc v)
    (base : ChosenClass (word c.call.args 7).toNat sc) (chosen : ChosenClass (word c.call.args 7).toNat (sc+1))
    (low : sc < 32) (even : sc % 2 = 0) : Reaches c 29 15 Fn.__libc_malloc_impl.b15 v := by
  have extend : ∀ i, i < 32 → i % 2 = 0 → let a := (BitVec.ofNat 64 i).setWidth 32 ||| 1
    a.signExtend 64 = BitVec.ofNat 64 (i+1) ∧ a.setWidth 64 = BitVec.ofNat 64 (i+1) := by decide +kernel
  have index : ∀ i, i < 48 → ctxAddr + (BitVec.ofNat 64 i <<< 3) + 80 = activeAddr i := by decide +kernel
  have small : sc+1 < 48 := by omega
  have mem := (saved_inv hp).2.1
  have active := active_fact mem small
  have rd := usageReadable hp small
  have ev := Fn.__libc_malloc_impl.b15_eval image.code (saved c.call) place___libc_malloc_impl v
  have ctx := h.context
  have dx := h.classArg
  unfold word at ctx dx
  simp only [ctx, dx, (extend sc low even).1, (extend sc low even).2, index _ small, rd,
    active.1, active.2, Refine.testFlags_ZF, BitVec.and_self, ↓reduceIte] at ev
  by_cases zero : c.H.active (sc+1) = 0
  · simp only [zero,beq_self_eq_true,↓reduceIte] at ev
    apply advance (dest := Fn.__libc_malloc_impl.b44) (fuel := 5) ev rfl (by decide)
    exact emptyCandidate ⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩ (by rfl) base chosen small
  · have nz : (c.H.active (sc+1) == 0) = false := beq_eq_false_iff_ne.mpr zero
    simp only [nz,Bool.false_eq_true,↓reduceIte] at ev
    apply advance (dest := Fn.__libc_malloc_impl.b16) (fuel := 20) ev rfl (by decide)
    cases ring : c.H.rings (sc+1) with
    | nil => simp [HeapState.active, ring] at zero
    | cons addr rest =>
      obtain ⟨_,g,member,ha,hc⟩ := hp.inv.1.ringClass (sc+1) addr (ring ▸ List.mem_cons_self)
      have ptr : c.H.active (sc+1) = g.addr := by simp [HeapState.active,ring,ha]
      have facts : MetaFacts (saved c.call) g := MetaFacts.of_fields fun field hf =>
        mem.fields field (HeapState.mem_fields_meta member hf)
      apply readAvailable _ (Head.mk (sc:=sc) member base (hc ▸ chosen) (hc ▸ small) facts)
      exact ⟨⟨⟨h.req,h.sp,h.ctl,h.df⟩,h.lock,h.context,h.classArg⟩,by rw [hc]; rfl,ptr⟩

end ProvableZdr.Mallocng.Malloc.Public.Promotion
