import ProvableZdr.Mallocng.Malloc.SizeStores
import ProvableZdr.Mallocng.VacantRange

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range AllInjective KeptBytes NumDisjoint)

/-- State after storing the terminating byte and any extended reserve. -/
def tailStore (m : KernelData) (end_ : BitVec 64) (r : Nat) : KernelData :=
  if r = 0 then m else
    let z := memStore m (end_ - BitVec.ofNat 64 r) (0 : BitVec 8)
    if 5 ≤ r then extendedReserve z end_ (BitVec.ofNat 32 r) else z

def tailWrites (end_ : BitVec 64) (r : Nat) : List Range :=
  if r = 0 then [] else (end_ - BitVec.ofNat 64 r,1) ::
    (if 5 ≤ r then [(end_-4,4),(end_-5,1)] else [])

theorem tailStore_kept (m : KernelData) (end_ : BitVec 64) (r : Nat) :
    KeptBytes m (tailStore m end_ r) (tailWrites end_ r) := by
  unfold tailStore tailWrites
  split
  · exact .refl _ _
  · split
    · exact ((KeptBytes.store m _ (0 : BitVec 8)).trans (KeptBytes.store _ _ (BitVec.ofNat 32 r))).trans
        (KeptBytes.store _ _ (0 : BitVec 8))
    · exact .store _ _ _

theorem slotHeader_kept (m : KernelData) (p : BitVec 64) (idx : BitVec 8) (off : BitVec 16) :
    KeptBytes m (slotHeader m p idx off) [(p-3,1),(p-2,2)] :=
  (KeptBytes.store m _ idx).trans (KeptBytes.store _ _ off)

private theorem atSub (p : BitVec 64) {n : Nat} (le : n ≤ p.toNat) :
    (p-BitVec.ofNat 64 n).toNat = p.toNat-n := ProvableZdr.Llama2c.rsp_sub_toNat le

/-- Every write made by set_size, including the dword and both possible zero bytes,
lies inside the selected vacant slot. -/
theorem setSize_interior {E H g s n} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (geom : SlotGeom g s) (live : s.occ = .user n) :
    ∀ w ∈ [(s.ptr-3,1),(s.ptr-2,2)] ++ tailWrites (HeapState.slotEnd g s.idx) (HeapState.reservedOf g s n) ++
      [(s.ptr-3,1)], SlotInterior g s.idx w := by
  have p := geom.ptrNat wf hg
  have e := geom.endNat wf hg
  have begin_ := geom.inSlot.1
  have room := geom.inSlot.2
  have used := (geom.user n live).1
  let r := HeapState.reservedOf g s n
  let end_ := HeapState.slotEnd g s.idx
  have value : r = end_.toNat - s.ptr.toNat - n := rfl
  have p3 := atSub s.ptr (by omega : 3 ≤ s.ptr.toNat)
  have p2 := atSub s.ptr (by omega : 2 ≤ s.ptr.toNat)
  have tail := atSub end_ (by omega : r ≤ end_.toNat)
  have e4 := atSub end_ (by dsimp [end_]; omega : 4 ≤ end_.toNat)
  have e5 := atSub end_ (by dsimp [end_]; omega : 5 ≤ end_.toNat)
  have en : end_.toNat = g.group.toNat + 16 + g.stride*(s.idx+1) - 4 := e
  intro w hw
  rcases List.mem_append.mp hw with init | last
  · rcases List.mem_append.mp init with hdr | t
    · rcases List.mem_cons.mp hdr with rfl | hdr
      · exact ⟨by dsimp; omega, by dsimp; omega⟩
      · obtain rfl := List.mem_singleton.mp hdr; exact ⟨by dsimp; omega, by dsimp; omega⟩
    · change w ∈ tailWrites end_ r at t
      unfold tailWrites at t
      split at t
      · cases t
      · rename_i nz
        rcases List.mem_cons.mp t with rfl | t
        · constructor
          · change _ ≤ (end_-BitVec.ofNat 64 r).toNat + 3
            rw [tail]; omega
          · change (end_-BitVec.ofNat 64 r).toNat + 1 + 4 ≤ _
            rw [tail]; omega
        · split at t
          · rcases List.mem_cons.mp t with rfl | t
            · exact ⟨by dsimp; omega, by dsimp; omega⟩
            · obtain rfl := List.mem_singleton.mp t; exact ⟨by dsimp; omega, by dsimp; omega⟩
          · cases t
  · obtain rfl := List.mem_singleton.mp last; exact ⟨by dsimp; omega, by dsimp; omega⟩

end ProvableZdr.Mallocng.Malloc
