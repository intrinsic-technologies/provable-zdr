import ProvableZdr.Mallocng.Malloc.SizeTail
import ProvableZdr.Mallocng.UserInstall
import ProvableZdr.Mallocng.MemOps

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective KeptBytes StepsLe)

private theorem encodedTag {g s n} (geom : SlotGeom g s) (live : s.occ = .user n) :
    sizeByte (BitVec.ofNat 8 s.idx) (HeapState.reservedOf g s n) = s.hdr := by
  simp only [sizeByte, ← geom.hdrIdx, ← (geom.user n live).2]
  exact (show ∀ b : BitVec 8, (BitVec.ofNat 8 (b.toNat%32) &&& 31) + BitVec.ofNat 8 (32*(b.toNat/32)) = b by decide) _

private theorem sizeOffset {g s} (geom : SlotGeom g s) :
    ((s.ptr-g.group-16) >>> 4).setWidth 16 = BitVec.ofNat 16 s.offset := by
  have zero (a b : BitVec 64) : (a+16+b-a-16) = b := by bv_omega
  rw [geom.ptrEq, Meta.storage, zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := geom.offsetLt
  omega

private theorem sizeReserve (end_ p : BitVec 64) (n : Nat) (fits : p.toNat+n ≤ end_.toNat) :
    (end_-p).setWidth 32 - (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 (end_.toNat-p.toNat-n) := by
  have e := end_.isLt
  have pHi := p.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The lifted in-band stores install the slot in the concrete invariant. They
return the new live allocation and preserve all other caller buffers. -/
theorem install_from_header {E H g s n m} (v : Regs) (st : List (Frame KernelData))
    (inv : HeapInv E m H) (hg : g ∈ H.metas) (owner : g.addr = s.owner)
    (geom : SlotGeom g s) (live : s.occ = .user n) (inj : AllInjective m) (code : E.code = image.code)
    (vacant : ∀ t ∈ H.slots, g.addr = t.owner → s.idx ≠ t.idx)
    (bounded : HeapState.reservedOf g s n < 2^31)
    (ptr : word v 0 = s.ptr) (end_ : word v 6 = HeapState.slotEnd g s.idx)
    (greg : word v 15 = g.addr) (ix : (word v 12).setWidth 8 = BitVec.ofNat 8 s.idx)
    (req : word v 5 = BitVec.ofNat 64 n) (check : memLoad m (s.ptr-4) 8 = 0) :
    ∃ w z, StepsLe image 64 (blk 66 Fn.__libc_malloc_impl.b66 v m st) (blk 70 Fn.__libc_malloc_impl.b70 w z st) ∧
      SizeKeeps v w ∧ (∃ W, KeptBytes m z W ∧ ∀ site ∈ W, SlotInterior g s.idx site) ∧
      HeapInv E z (H.addSlot s) ∧ NewAlloc E z H (H.addSlot s) s.ptr n ∧
      BytesKept m z H.allocs := by
  let p := s.ptr
  let e := HeapState.slotEnd g s.idx
  let r := HeapState.reservedOf g s n
  let i := BitVec.ofNat 8 s.idx
  let off := BitVec.ofNat 16 s.offset
  let z := setSizeStore m p e i off r
  have wf := inv.1
  have mem := inv.2.1
  have pN : p.toNat = g.group.toNat+16+16*s.offset := geom.ptrNat wf hg
  have eN : e.toNat = g.group.toNat+16+g.stride*(s.idx+1)-4 := geom.endNat wf hg
  have user := (geom.user n live).1
  have room : p.toNat+n ≤ e.toNat := by omega
  have reserveN : r = e.toNat-p.toNat-n := rfl
  have tailRoom : p.toNat+r ≤ e.toNat := by omega
  have lo : 4 ≤ p.toNat := by omega
  have ei : g.stride*(s.idx+1) ≤ g.stride*(g.lastIdx+1) := Nat.mul_le_mul_left g.stride (Nat.succ_le_succ geom.idxLe)
  obtain ⟨root, _, prov, hr, w⟩ := wf.groupRoot g hg
  obtain ⟨rootR,rootW⟩ := mem.rw _ hr rfl
  rw [code] at rootW
  have range := wf.regionsLow _ hr
  have subL : root.group.toNat ≤ g.group.toNat := w.1
  have subH : g.group.toNat+(16+g.stride*(g.lastIdx+1)) ≤ root.group.toNat + root.maplen*4096 := w.2
  change root.group.toNat+root.maplen*4096 ≤ Memory.userLimit at range
  have up : e.toNat ≤ root.group.toNat+root.maplen*4096 := by rw [eN]; omega
  have high : e.toNat ≤ Memory.userLimit := Nat.le_trans up range
  have access (a : BitVec 64) (k : Nat) (l : p.toNat-4 ≤ a.toNat) (h : a.toNat+k ≤ e.toNat) :
      Readable m a k ∧ Writable image.code m a k :=
    ⟨rootR.sub (by dsimp only; omega) (by dsimp only; omega),rootW.sub (by dsimp only; omega) (by dsimp only; omega)⟩
  have p4 : (p-4).toNat = p.toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat lo
  have p3 : (p-3).toNat = p.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3 ≤ p.toNat)
  have p2 : (p-2).toNat = p.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2 ≤ p.toNat)
  have hdr := access (p-3) 1 (by omega) (by omega)
  have ofs := access (p-2) 2 (by omega) (by omega)
  have er : (e-BitVec.ofNat 64 r).toNat = e.toNat-r := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have e4 : (e-4).toNat = e.toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 4 ≤ e.toNat)
  have e5 : (e-5).toNat = e.toNat-5 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 5 ≤ e.toNat)
  have nr (pos : 0<r) := access (e-BitVec.ofNat 64 r) 1 (by omega) (by omega)
  have dr (large : 5≤r) := access (e-4) 4 (by omega) (by omega)
  have sr (large : 5≤r) := access (e-5) 1 (by omega) (by omega)
  have f := MetaFacts.of_fields fun a ha => mem.fields a (HeapState.mem_fields_meta hg ha)
  have rights := fun h => And.intro (dr h).2 (sr h).2
  obtain ⟨u,path,keep⟩ := setSize_run v m st p g.group e r i off inj lo high tailRoom bounded ptr end_ ix
    (greg ▸ f.group.1) (greg ▸ f.group.2) (sizeOffset geom) (by rw [req]; exact sizeReserve e p n room)
    hdr.1 hdr.2 ofs.2 (fun h => (nr h).2) rights
  have frame := setSize_kept m p e i off r
  obtain ⟨at4,at3,at2⟩ := setSize_header (idx:=i) (off:=off) inj lo tailRoom high hdr.2 ofs.2 check
  obtain ⟨nt,dt⟩ := setSize_tail (idx:=i) (off:=off) inj lo tailRoom high (fun h => (nr h).2) rights
  refine ⟨u,z,path,keep,⟨_,frame,setSize_interior wf hg geom live⟩,inv.addUser hg owner geom live vacant inj frame (setSize_interior wf hg geom live) ?_ ?_⟩
  · intro a ha
    simp only [HeapState.slotFieldsOf,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨frame.readable (access (p-4) 1 (by omega) (by omega)).1,at4⟩
    · exact ⟨frame.readable hdr.1,by simpa using at3.trans (encodedTag geom live)⟩
    · exact ⟨frame.readable ofs.1,by simpa [off,BitVec.setWidth_ofNat_of_le (by decide : 16 ≤ 64)] using at2⟩
  · intro a ha
    simp only [HeapState.tailFieldsOf,live] at ha
    change a ∈ (if r=0 then [] else [⟨e-BitVec.ofNat 64 r,1,0⟩]) ++
      (if 5≤r then [⟨e-4,4,BitVec.ofNat 64 r⟩,⟨e-5,1,0⟩] else []) at ha
    rcases List.mem_append.mp ha with h | h
    · split at h
      · cases h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨frame.readable (nr (by omega)).1, nt (by omega)⟩
    · split at h
      · rename_i large
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨frame.readable (dr large).1,by simpa [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)] using (dt large).1⟩
        · obtain rfl := List.mem_singleton.mp h; exact ⟨frame.readable (sr large).1,(dt large).2⟩
      · cases h

end ProvableZdr.Mallocng.Malloc
