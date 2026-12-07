import ProvableZdr.Mallocng.AllocSlot.InitReadback
import ProvableZdr.Mallocng.GroupGeometry

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes)

private theorem lowLoad (m : KernelData) (p : BitVec 64) {n : Nat} (w : Nat) (width : w % 8 = 0) (le : w ≤ n) :
    (memLoad m p n).setWidth w = memLoad m p w := by
  rw [BitVec.setWidth_eq_extractLsb' le, VM.extractLsb'_memLoad m p 0 w (by decide) width (by omega)]
  simp

/-- Restore the full packed meta word from the executable's two-byte store
and the map length already present in the remaining six bytes. -/
theorem InitReads.word {m g} (reads : InitReads m g)
    (upper : memLoad m (g.addr+34) 48 = g.word.extractLsb' 16 48) :
    memLoad (groupInitOutput m g) (g.addr+32) 64 = g.word := by
  let z := groupInitOutput m g
  let x := memLoad z (g.addr+32) 64
  have low : x.extractLsb' 0 16 = g.word.extractLsb' 0 16 := by
    rw [← BitVec.setWidth_eq_extractLsb' (by decide : 16≤64), ← BitVec.setWidth_eq_extractLsb' (by decide : 16≤64)]
    exact (lowLoad z _ 16 (by decide) (by decide)).trans reads.flags
  have addr : g.addr+32+BitVec.ofNat 64 (16/8)=g.addr+34 := by bv_omega
  have high : x.extractLsb' 16 48 = g.word.extractLsb' 16 48 := by
    change (memLoad z (g.addr+32) 64).extractLsb' 16 48 = _
    rw [VM.extractLsb'_memLoad z _ 16 48 (by decide) (by decide) (by decide),addr]
    exact reads.pages.trans upper
  change x=g.word
  calc x = x.extractLsb' 16 48 ++ x.extractLsb' 0 16 := (BitVec.extractLsb'_append_extractLsb' (w:=48) (len:=16) (x:=x)).symm
       _ = g.word := by rw [high,low,BitVec.extractLsb'_append_extractLsb']

theorem groupWord_upper {sc last pages : Nat} (cls : sc < 64) (idx : last < 32) :
    (BitVec.ofNat 64 (pages*4096)).extractLsb' 16 48 = (groupWord sc last pages).extractLsb' 16 48 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, groupWord, Nat.shiftRight_eq_div_pow]
  omega

/-- The common initializer establishes all eight tracked meta fields after
taking the first available slot. -/
theorem groupInit_metaFields {m g} (a : InitArea m g) (reads : InitReads m g)
    (prev : memLoad m g.addr 64 = g.prev) (next : memLoad m (g.addr+8) 64 = g.next)
    (upper : memLoad m (g.addr+34) 48 = g.word.extractLsb' 16 48) :
    ∀ f ∈ HeapState.metaFieldsOf {g with avail := g.avail-1}, f.Holds (groupInitOutput m g) := by
  let z := groupInitOutput m g
  have area := a.kept (groupInit_kept m g)
  have rw0 : Readable z g.addr 8 := area.metaR.sub (by omega) (by omega)
  have full := reads.word upper
  have byte : memLoad z (g.addr+32) 8 = g.word.setWidth 8 :=
    (lowLoad z (g.addr+32) 8 (by decide) (by decide : 8≤64)).symm.trans (congrArg (BitVec.setWidth 8) full)
  intro f hf
  simp only [HeapState.metaFieldsOf,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rw0,(reads.prev.trans prev).trans (BitVec.setWidth_eq _).symm⟩
  · exact ⟨(area.metaRW 8 8 (by decide)).1,(reads.next.trans next).trans (BitVec.setWidth_eq _).symm⟩
  · exact ⟨(area.metaRW 16 8 (by decide)).1,reads.group.trans (BitVec.setWidth_eq _).symm⟩
  · exact ⟨(area.metaRW 24 4 (by decide)).1,reads.avail.trans (setWidth_32 _).symm⟩
  · exact ⟨(area.metaRW 28 4 (by decide)).1,reads.freed.trans (setWidth_32 _).symm⟩
  · exact ⟨(area.metaRW 32 8 (by decide)).1,full.trans (BitVec.setWidth_eq _).symm⟩
  · exact ⟨(area.metaRW 32 2 (by decide)).1,reads.flags⟩
  · exact ⟨(area.metaRW 32 1 (by decide)).1,byte⟩

end ProvableZdr.Mallocng.AllocSlot
