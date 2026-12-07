import ProvableZdr.Mallocng.Malloc.CycleRun
import ProvableZdr.Mallocng.AllocSlot.CycleOffset

namespace ProvableZdr.Mallocng.Malloc
open X86 X86Proofs LinuxUser
open AllocSlot (userSlot cycleOffset)

/-- Physical layouts accepted at the entry to the release malloc's common
slot-framing path. A class-stride group carries its 16-bit offset bound. -/
inductive UserLayout (g : Meta) (n : Nat) : Prop where
  | regular (cls : g.sc<48) (stride : g.stride=16*sizeClass g.sc)
      (units : sizeClass g.sc*(g.lastIdx+1)≤65536)
  | singleton (one : g.lastIdx=0) (mapped : 0<g.maplen) (pages : g.maplen≤256)
      (classes : 256≤sizeClass g.sc ∨ (g.maplen=1 ∧ 128≤sizeClass g.sc ∧ 2029≤n))
  | dedicated (cls : g.sc=63) (one : g.lastIdx=0) (pages : g.maplen=(n+20+4095)/4096)

private theorem reserve_of_stride {E H g s n} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (geom : SlotGeom g s) (small : g.stride<2^31) : HeapState.reservedOf g s n<2^31 := by
  have ptr := geom.ptrNat wf hg
  have lo := geom.inSlot.1
  unfold HeapState.reservedOf
  rw [geom.endNat wf hg,Nat.mul_succ]
  omega

/-- The chosen displacement is representable in the in-band header. The tail
count is also nonnegative as a signed 32-bit word, as required by block 67. -/
theorem UserLayout.choose {E H g i n} (layout : UserLayout g n) (wf : HeapWF E H)
    (hg : g ∈ H.metas) (idx : i≤g.lastIdx) (avail : g.avail.getLsbD i=false)
    (freed : g.freed.getLsbD i=false) (fits : n+4≤g.stride) (raw : Nat) :
    let shift := cycleOffset raw ((g.stride-4-n)/16)
    ∃ s, s.owner=g.addr ∧ s.idx=i ∧ s.occ=.user n ∧ SlotGeom g s ∧
      s.ptr=shiftedPtr (g.slotStart i) shift ∧ HeapState.reservedOf g s n<2^31 := by
  let a := cycleOffset raw ((g.stride-4-n)/16)
  cases layout with
  | regular cls stride units =>
    let s := userSlot g i (sizeClass g.sc*i+a) n
    have geom : SlotGeom g s := AllocSlot.class_enframe_geom wf hg raw cls idx avail freed stride units fits
    have size := (show ∀ c,c<48 → sizeClass c≤8191 by decide) _ cls
    refine ⟨s,rfl,rfl,rfl,geom,?_,reserve_of_stride wf hg geom (by omega)⟩
    change g.storage + BitVec.ofNat 64 (16 * (sizeClass g.sc*i+a)) = shiftedPtr (g.slotStart i) a
    simp only [shiftedPtr,Meta.slotStart,stride,Nat.mul_add,Nat.mul_assoc,BitVec.ofNat_add,BitVec.add_assoc]
  | singleton one mapped pages classes =>
    obtain rfl : i=0 := by omega
    let s := userSlot g 0 a n
    have geom : SlotGeom g s := AllocSlot.mapped_singleton_user_slot wf hg one mapped pages avail freed
      (AllocSlot.cycleOffset_bounds raw _).2 classes (AllocSlot.cycleOffset_fits raw _ _ fits)
    have stride : g.stride=g.maplen*4096-16 := by simp [Meta.stride,one,Nat.ne_of_gt mapped]
    exact ⟨s,rfl,rfl,rfl,geom,by simp [s,a,userSlot,shiftedPtr,Meta.slotStart],reserve_of_stride wf hg geom (by omega)⟩
  | dedicated cls one pages =>
    obtain rfl : i=0 := by omega
    let s := userSlot g 0 a n
    have geom : SlotGeom g s := AllocSlot.dedicated_enframe_geom wf hg raw cls one pages avail freed
    have hi := wf.extentLow hg
    have base : g.storage.toNat = g.group.toNat+16 := toNat_add_small (c:=16) (by unfold Memory.userLimit at hi; omega)
    have ptr := geom.ptrNat wf hg
    have bound := HeapState.reservedOf_lt_page (s:=s) one rfl pages (by omega)
    exact ⟨s,rfl,rfl,rfl,geom,by simp [s,a,userSlot,shiftedPtr,Meta.slotStart],by omega⟩

end ProvableZdr.Mallocng.Malloc
