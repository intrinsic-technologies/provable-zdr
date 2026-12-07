import ProvableZdr.Mallocng.Malloc.CycleStores
import ProvableZdr.Mallocng.UserInstall
import ProvableZdr.Mallocng.MemOps

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Range AllInjective KeptBytes)

theorem interiorWithinRoot {g : Meta} {i w root} (idx : i ≤ g.lastIdx)
    (site : SlotInterior g i w) (part : Within g.extent (root : Range)) : Within w root := by
  have start := site.start
  have stop := site.stop
  have bound : g.stride*(i+1) ≤ g.stride*(g.lastIdx+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ idx)
  obtain ⟨left,right⟩ := part
  change root.1.toNat ≤ g.group.toNat at left
  change g.group.toNat+(16+g.stride*(g.lastIdx+1)) ≤ root.1.toNat+root.2 at right
  exact ⟨by omega,by omega⟩

theorem interiorWritable {E H m g i w} (inv : HeapInv E m H) (hg : g ∈ H.metas) (idx : i ≤ g.lastIdx)
    (site : SlotInterior g i w) (code : E.code = image.code) : Writable image.code m w.1 w.2 := by
  obtain ⟨root,_,prov,reg,part⟩ := inv.1.groupRoot g hg
  have has := (inv.2.1.rw _ reg rfl).2
  rw [code] at has
  have sub := interiorWithinRoot idx site part
  exact has.sub sub.1 sub.2

/-- Writes strictly inside a vacant slot preserve the heap model and all live buffers. -/
theorem frameVacant {E H m z g i W} (inv : HeapInv E m H) (hg : g ∈ H.metas) (idx : i ≤ g.lastIdx)
    (vacant : ∀ t ∈ H.slots, g.addr = t.owner → i ≠ t.idx)
    (inj : AllInjective m) (writes : KeptBytes m z W) (site : ∀ w ∈ W, SlotInterior g i w) :
    HeapInv E z H ∧ BytesKept m z H.allocs := by
  obtain ⟨wf,mem,data⟩ := inv
  obtain ⟨root,_,prov,reg,part⟩ := wf.groupRoot g hg
  have high := wf.regionsLow _ reg
  have low {w} (hw : w ∈ W) : w.1.toNat+w.2 ≤ Memory.userLimit := Nat.le_trans (interiorWithinRoot idx (site _ hw) part).2 high
  refine ⟨⟨wf,mem.frame inj writes (fun w hw => ⟨low hw,wf.vacantRangeApart hg idx (site _ hw) vacant⟩),data.of_kept writes⟩,?_⟩
  intro a ha j hj
  obtain ⟨r,hr,_,_,finish⟩ := wf.allocsGroup a ha
  have limit := Nat.le_trans finish (wf.regionsLow r hr)
  have byte := toNat_add_ofNat limit hj
  apply writes.bytes _ (by omega)
  intro w hw
  apply inj.apart (by omega) (low hw)
  have apart := wf.vacantRangeAllocs hg idx (site _ hw) vacant a ha
  unfold ProvableZdr.Llama2c.NumDisjoint at apart ⊢
  dsimp only
  omega

def shiftWrites (start : BitVec 64) (a : Nat) : List Range :=
  [(start-2,2),(start-3,1),(shiftedPtr start a-4,1)]

theorem shiftStore_kept (m : KernelData) (start : BitVec 64) (a : Nat) :
    KeptBytes m (shiftStore m start a) (shiftWrites start a) :=
  ((KeptBytes.store m _ (BitVec.ofNat 16 a)).trans (KeptBytes.store _ _ (224 : BitVec 8))).trans
    (KeptBytes.store _ _ (0 : BitVec 8))

/-- For a positive shift the cleared check byte is separated from the group's
permanent boundary byte. The forward-marker writes fit the same vacant slot. -/
theorem shiftWrites_interior {E H g s a} (wf : HeapWF E H) (hg : g ∈ H.metas) (geom : SlotGeom g s)
    (pos : 0<a) (byte : a<256) (ptr : s.ptr = shiftedPtr (g.slotStart s.idx) a) :
    ∀ w ∈ shiftWrites (g.slotStart s.idx) a, SlotInterior g s.idx w := by
  let b := g.slotStart s.idx
  have start : b.toNat = g.group.toNat+16+g.stride*s.idx := wf.slotStartNat hg (Nat.le_succ_of_le geom.idxLe)
  have upper := wf.extentLow hg
  have last : g.stride*(s.idx+1) ≤ g.stride*(g.lastIdx+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ geom.idxLe)
  have cycle : s.ptr.toNat = b.toNat+16*a := by
    rw [ptr,shiftedPtr,toNat_add_small (by change b.toNat+16*a < 2^64; unfold Memory.userLimit at upper; rw [Nat.mul_succ] at last; omega)]
  have p := geom.ptrNat wf hg
  have fits := geom.inSlot.2
  have b2 : (b-2).toNat = b.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2 ≤ b.toNat)
  have b3 : (b-3).toNat = b.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3 ≤ b.toNat)
  have p4 : (s.ptr-4).toNat = s.ptr.toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 4 ≤ s.ptr.toNat)
  change ∀ w ∈ [(b-2,2),(b-3,1),(shiftedPtr b a-4,1)], _
  rw [← ptr]
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl <;> constructor <;> dsimp only <;> omega

end ProvableZdr.Mallocng.Malloc
