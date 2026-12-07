import ProvableZdr.Mallocng.AllocSlot.NestedSeparate
import ProvableZdr.Mallocng.AllocSlot.BoundarySame

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (KeptBytes AllInjective NumDisjoint)

theorem boundarySite {g : Meta} {i : Nat} (low : g.group.toNat+g.extent.2≤Memory.userLimit)
    (idx : i≤g.lastIdx+1) :
    (boundaryAt g.group g.stride i).toNat = g.group.toNat+12+g.stride*i ∧
    Within (boundaryAt g.group g.stride i,1) g.extent := by
  have equal : boundaryAt g.group g.stride i=g.slotStart i-4 := by
    unfold boundaryAt Meta.slotStart Meta.storage
    bv_omega
  have le := Nat.mul_le_mul_left g.stride idx
  refine ⟨?_,?_⟩
  · exact equal ▸ sentinelNat low idx
  · rw [equal]
    have st := sentinelNat low idx
    constructor <;> dsimp only [Meta.extent] <;> omega

/-- A nested check byte lies in the vacant parent slot, except when its
last boundary equals the permanent zero byte of the parent. -/
theorem boundaryParentSite {E H p s i} {g : Meta} (wf : HeapWF E H) (hp : p∈H.metas) (geom : SlotGeom p s)
    (ptr : s.ptr=g.group) (fits : 16*s.offset+g.extent.2≤p.stride*(s.idx+1))
    (idx : i≤g.lastIdx+1) :
    SlotInterior p s.idx (boundaryAt g.group g.stride i,1) ∨
      boundaryAt g.group g.stride i=p.slotStart (s.idx+1)-4 := by
  have pos := geom.ptrNat wf hp
  rw [ptr] at pos
  have slot : p.stride*(s.idx+1)≤p.stride*(p.lastIdx+1) := Nat.mul_le_mul_left p.stride (Nat.succ_le_succ geom.idxLe)
  have low := wf.extentLow hp
  have child : g.group.toNat+g.extent.2≤Memory.userLimit := by omega
  have atByte := (boundarySite child idx).1
  have stop := sentinelNat (wf.extentLow hp) (i:=s.idx+1) (Nat.succ_le_succ geom.idxLe)
  by_cases same : boundaryAt g.group g.stride i=p.slotStart (s.idx+1)-4
  · exact .inr same
  · have ne : (boundaryAt g.group g.stride i).toNat ≠ (p.slotStart (s.idx+1)-4).toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    have le := Nat.mul_le_mul_left g.stride idx
    change 16*s.offset+(16+g.stride*(g.lastIdx+1))≤_ at fits
    have beginAt := geom.inSlot.1
    left
    constructor <;> dsimp only <;> omega

private theorem clearFrame {E H} {g : Meta} (m : KernelData) (inv : HeapInv E m H)
    (inj : AllInjective m) (area : Writable image.code m g.group g.extent.2)
    (sites : ∀ j, j≤g.lastIdx+1 →
      (∀ f∈H.fields,NumDisjoint f.range (boundaryAt g.group g.stride j,1)) ∨
      (⟨boundaryAt g.group g.stride j,1,0⟩ : Field)∈H.fields)
    (n i : Nat) (bound : i+n≤g.lastIdx+2) :
    HeapInv E (clearBoundaries g.group g.stride n i m) H := by
  induction n generalizing i m with
  | zero => exact inv
  | succ n ih =>
    have le : i≤g.lastIdx+1 := by omega
    let a := boundaryAt g.group g.stride i
    let m' := memStore m a (0:BitVec 8)
    have k : KeptBytes m m' [(a,1)] := .store _ _ _
    have wr : Writable image.code m a 1 := boundaryWritable area le
    have mem : HeapMem E m' H := by
      rcases sites i le with dis|pinned
      · apply inv.2.1.frame inj k
        intro w hw
        obtain rfl := List.mem_singleton.mp hw
        exact ⟨wr.1,dis⟩
      · have old : memLoad m a 8=0 := (inv.2.1.fields _ pinned).2
        exact inv.2.1.frame inj (storeSameByte wr old) (by simp)
    exact ih m' ⟨inv.1,mem,inv.2.2.of_kept k⟩ (inj.of_space k.space) (k.writable area) (i+1) (by omega)

/-- The entire executable boundary loop preserves the parent heap including
its newly occupied backing slot. A coincident permanent sentinel already reads zero. -/
theorem nested_boundaries_inv {E H m p s} {g : Meta} (wf : HeapWF E H) (hp : p∈H.metas) (owner : p.addr=s.owner)
    (geom : SlotGeom p s) (nested : s.occ=.group g.addr) (ptr : s.ptr=g.group)
    (fits : 16*s.offset+g.extent.2≤p.stride*(s.idx+1))
    (vacant : ∀ t∈H.slots,p.addr=t.owner → s.idx≠t.idx)
    (inv : HeapInv E m (H.addSlot s)) (inj : AllInjective m)
    (area : Writable image.code m g.group g.extent.2) :
    HeapInv E (clearBoundaries g.group g.stride (g.lastIdx+2) 0 m) (H.addSlot s) := by
  apply clearFrame m inv inj area _ _ _ (by omega)
  intro j le
  rcases boundaryParentSite wf hp geom ptr fits le with site|same
  · left
    intro f hf
    rcases HeapState.addSlot_fieldCases wf hp owner hf with old|hdr|tail
    · exact wf.vacantRangeApart hp geom.idxLe site vacant f old
    · have endAt := (geom.headerFieldSite wf hp hdr).2
      rw [ptr] at endAt
      have start := (boundarySite area.1 le).1
      exact .inl (by dsimp only [Field.range]; omega)
    · simp [HeapState.tailFieldsOf,nested] at tail
  · right
    rw [same]
    apply HeapState.mem_fields_group (H:=H.addSlot s) (g:=p) hp
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨s.idx+1,List.mem_range.mpr (by have := geom.idxLe;omega),rfl⟩

end ProvableZdr.Mallocng.AllocSlot
