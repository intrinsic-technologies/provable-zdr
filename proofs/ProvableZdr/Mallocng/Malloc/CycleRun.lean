import ProvableZdr.Mallocng.Malloc.CycleFrame
import ProvableZdr.Mallocng.Malloc.SizeInstall

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Range AllInjective KeptBytes StepsLe)

theorem CycleKeeps.trans {v w u : Regs} (a : CycleKeeps v w) (b : CycleKeeps w u) : CycleKeeps v u :=
  fun i hi a0 a2 az => (b i hi a0 a2 az).trans (a i hi a0 a2 az)

theorem CycleKeeps.word {v w : Regs} (h : CycleKeeps v w) (i : Nat) (hi : i<Reg.count := by decide)
    (a0 : i ≠ 0 := by decide) (a2 : i ≠ 2 := by decide) (az : i ≠ 19 := by decide) :
    word w i hi = word v i hi := congrArg (Value.get 64) (h i hi a0 a2 az)

/-- From the offset test to the normal header. Both possible paths provide the
zero check byte and keep the old heap and its live buffers. -/
theorem shift_run {E H m g s} (v : Regs) (st : List (Frame KernelData)) (a : Nat)
    (inv : HeapInv E m H) (hg : g ∈ H.metas) (geom : SlotGeom g s)
    (vacant : ∀ t ∈ H.slots, g.addr=t.owner → s.idx≠t.idx)
    (inj : AllInjective m) (code : E.code=image.code) (byte : a<256)
    (base : word v 0 = g.slotStart s.idx) (offset : (word v 2).setWidth 32=BitVec.ofNat 32 a)
    (ptr : s.ptr=shiftedPtr (g.slotStart s.idx) a) :
    ∃ w z W, StepsLe image 24 (blk 64 Fn.__libc_malloc_impl.b64 v m st)
        (blk 66 Fn.__libc_malloc_impl.b66 w z st) ∧
      CycleKeeps v w ∧ word w 0=s.ptr ∧ memLoad z (s.ptr-4) 8=0 ∧
      HeapInv E z H ∧ KeptBytes m z W ∧ (∀ x ∈ W, SlotInterior g s.idx x) ∧ BytesKept m z H.allocs := by
  let b := g.slotStart s.idx
  obtain ⟨u,step,at0,at2,ku⟩ := b64_offset v m st a byte offset
  by_cases zero : a=0
  · subst a
    rw [ite_eq_left rfl] at step
    have eq : s.ptr=b := by simpa [b,shiftedPtr] using ptr
    have field : (⟨b-4,1,0⟩ : Field) ∈ HeapState.groupFieldsOf g := List.mem_append_right _
      (List.mem_map.mpr ⟨s.idx,List.mem_range.mpr (by have := geom.idxLe; omega),rfl⟩)
    have check := (inv.2.1.fields _ (HeapState.mem_fields_group hg field)).2
    exact ⟨u,m,[],StepsLe.blockAt (n:=24) func_malloc step (by decide),ku,at0.trans (base.trans eq.symm),
      eq ▸ check,inv,.refl _ _,by simp,fun _ _ _ _ => rfl⟩
  · rw [ite_eq_right zero] at step
    have inside := shiftWrites_interior inv.1 hg geom (by omega : 0<a) byte ptr
    have writable {x} (hx : x ∈ shiftWrites b a) := interiorWritable inv hg geom.idxLe (inside x hx) code
    have w16 := writable (x:=(b-2,2)) (by simp [shiftWrites])
    have w8 := writable (x:=(b-3,1)) (by simp [shiftWrites])
    have w4 := writable (x:=(shiftedPtr b a-4,1)) (by simp [shiftWrites])
    obtain ⟨w,move,atPtr,kw⟩ := b65_shift u m st b a byte (at0.trans base) ((congrArg (BitVec.setWidth 32) at2).trans offset) w16 w8 w4
    have writes := shiftStore_kept m b a
    obtain ⟨inv',users⟩ := frameVacant inv hg geom.idxLe vacant inj writes inside
    have check : memLoad (shiftStore m b a) (shiftedPtr b a-4) 8 = 0 := memLoad_memStore_kernel image.code _ _
      (by decide) (by decide) _ ((w4.memStore (b-2) (BitVec.ofNat 16 a)).memStore (b-3) (224 : BitVec 8))
    exact ⟨w,_,_,(StepsLe.blockAt (n:=8) func_malloc step (by decide)).trans (StepsLe.blockAt (n:=16) func_malloc move (by decide)),
      ku.trans kw,atPtr.trans ptr.symm,ptr ▸ check,inv',writes,inside,users⟩

/-- The cycling offset and size tail return the new live allocation. Every
write stays inside the selected vacancy, including writes at its old header. -/
theorem install_from_offset {E H g s n m} (v : Regs) (st : List (Frame KernelData)) (a : Nat)
    (inv : HeapInv E m H) (hg : g ∈ H.metas) (owner : g.addr = s.owner)
    (geom : SlotGeom g s) (live : s.occ = .user n) (inj : AllInjective m) (code : E.code = image.code)
    (vacant : ∀ t ∈ H.slots, g.addr = t.owner → s.idx ≠ t.idx)
    (bounded : HeapState.reservedOf g s n < 2^31) (byte : a<256)
    (base : word v 0=g.slotStart s.idx) (offset : (word v 2).setWidth 32=BitVec.ofNat 32 a)
    (ptr : s.ptr=shiftedPtr (g.slotStart s.idx) a) (end_ : word v 6 = HeapState.slotEnd g s.idx)
    (greg : word v 15 = g.addr) (ix : (word v 12).setWidth 8 = BitVec.ofNat 8 s.idx)
    (req : word v 5 = BitVec.ofNat 64 n) :
    ∃ u w z W, StepsLe image 88 (blk 64 Fn.__libc_malloc_impl.b64 v m st) (blk 70 Fn.__libc_malloc_impl.b70 w z st) ∧
      CycleKeeps v u ∧ SizeKeeps u w ∧ word w 0 = s.ptr ∧ KeptBytes m z W ∧
      (∀ x ∈ W, SlotInterior g s.idx x) ∧ HeapInv E z (H.addSlot s) ∧ NewAlloc E z H (H.addSlot s) s.ptr n ∧
      BytesKept m z H.allocs := by
  obtain ⟨u,m',S,pre,ku,at0,check,i',ks,inside,users⟩ := shift_run v st a inv hg geom vacant inj code byte base offset ptr
  obtain ⟨w,z,post,kw,⟨T,kt,sites⟩,i'',alloc,users'⟩ := install_from_header u st i' hg owner geom live
    (inj.of_space ks.space) code vacant bounded at0 ((ku.word 6).trans end_) ((ku.word 15).trans greg)
    ((congrArg (BitVec.setWidth 8) (ku.word 12)).trans ix) ((ku.word 5).trans req) check
  exact ⟨u,w,z,S++T,pre.trans post,ku,kw,(kw.word 0).trans at0,ks.trans kt,
    fun x hx => (List.mem_append.mp hx).elim (inside x) (sites x),i'',alloc,
    fun x hx i hi => (users' x hx i hi).trans (users x hx i hi)⟩

end ProvableZdr.Mallocng.Malloc
