import ProvableZdr.Mallocng.AllocSlot.ParentFrame
import ProvableZdr.Mallocng.AllocSlot.NestedSizeHead

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (KeptBytes AllInjective NumDisjoint Range Call)
open Malloc (slotHeader slotHeader_kept)

def parentHeader (m : KernelData) (p : Meta) (i : Nat) : KernelData :=
  let s := parentSlot p i
  slotHeader m s.ptr (BitVec.ofNat 8 i) (BitVec.ofNat 16 s.offset)

theorem parentHeader_kept (m : KernelData) (p : Meta) (i : Nat) :
    let s := parentSlot p i
    KeptBytes m (parentHeader m p i) [(s.ptr-3,1),(s.ptr-2,2)] := slotHeader_kept _ _ _ _

theorem parentHeader_fields {E H m p i addr} (inv : HeapInv E m H) (inj : AllInjective m)
    (hp : p∈H.metas) (geom : SlotGeom p (parentSlot p i)) (issued : H.Issued addr)
    (code : E.code=image.code) (initial : (parentSlot p i).ptr=p.slotStart i) :
    let s := parentSlot p i
    let z := parentHeader m p i
    memLoad z (s.ptr-4) 8=0 ∧ memLoad z (s.ptr-2) 16=BitVec.ofNat 16 s.offset := by
  intro s z
  have area := nestedMark_area inv hp geom code issued
  have k := parentHeader_kept m p i
  obtain ⟨r2,w2,_⟩ := area.fields ⟨s.ptr-2,2,BitVec.ofNat 64 s.offset⟩ (by simp [s,HeapState.slotFieldsOf])
  have ix : i≤p.lastIdx := geom.idxLe
  have sent : (⟨p.slotStart i-4,1,0⟩ : Field)∈HeapState.groupFieldsOf p := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  have chk := inv.2.1.fields _ (HeapState.mem_fields_group hp sent)
  have prev : memLoad m (s.ptr-4) 8=0 := initial ▸ chk.2
  have start := geom.ptrNat inv.1 hp
  change s.ptr.toNat=_ at start
  have p4 : (s.ptr-4).toNat=s.ptr.toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 4≤s.ptr.toNat)
  have p3 : (s.ptr-3).toNat=s.ptr.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3≤s.ptr.toNat)
  have p2 : (s.ptr-2).toNat=s.ptr.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2≤s.ptr.toNat)
  constructor
  · apply Eq.trans (k.load_disj inj (show (s.ptr-4).toNat+1≤Memory.userLimit by rw [initial];exact chk.1.1) ?_) prev
    intro w hw
    change w∈[(s.ptr-3,1),(s.ptr-2,2)] at hw
    rcases List.mem_cons.mp hw with rfl|tail
    · exact ⟨area.tag.1.1,.inl (by dsimp only;omega)⟩
    · obtain rfl := List.mem_singleton.mp tail;exact ⟨r2.1,.inl (by dsimp only;omega)⟩
  · exact memLoad_memStore_kernel image.code _ (s.ptr-2) (by decide) (by decide) _
      (w2.memStore (s.ptr-3) (BitVec.ofNat 8 i))

/-- The stored offset fits in two bytes and is measured in sixteen-byte units
from the parent's storage, as the lifted block computes it. -/
theorem parentOffset_value (p : Meta) (i : Nat) :
    let s := parentSlot p i
    ((s.ptr-p.group-16) >>> 4).setWidth 16=BitVec.ofNat 16 s.offset := by
  intro s
  have ptr : s.ptr=p.group+16+BitVec.ofNat 64 (16*s.offset) := rfl
  rw [ptr,show ∀ a b : BitVec 64, a+16+b-a-16=b by intro a b;bv_omega]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  omega

end ProvableZdr.Mallocng.AllocSlot
