import ProvableZdr.Mallocng.AllocSlot.NestedBoundary
import ProvableZdr.Mallocng.AllocSlot.MappedPrepare

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (KeptBytes AllInjective NumDisjoint Range)

theorem boundaryWritesWithin {g : Meta} (lo : g.group.toNat+g.extent.2≤Memory.userLimit)
    (n i : Nat) (count : i+n≤g.lastIdx+2) {w : Range} (hw : w∈boundaryWrites g.group g.stride n i) :
    Within w g.extent ∧ g.group.toNat+12≤w.1.toNat := by
  induction n generalizing i with
  | zero => exact False.elim (List.not_mem_nil hw)
  | succ n ih =>
    rcases List.mem_cons.mp hw with rfl|tail
    · obtain ⟨at_,site⟩ := boundarySite lo (by omega : i≤g.lastIdx+1)
      exact ⟨site,by dsimp only; omega⟩
    · exact ih (i+1) (by omega) tail

/-- The nested loop preserves the issued meta's links and map-length word,
the old active byte, and the caller spill. Its first store is at group+12. -/
theorem nestedLoopInputs {E H m} {g : Meta} (inv : HeapInv E m H) (inj : AllInjective m) (slot : AreaSlot H g.addr)
    (back : HasBacking H g) {b : BitVec 64} (rd : Readable m b 16)
    (stack : ∀ r∈H.regions, NumDisjoint (b,16) r.range) :
    let z := clearBoundaries g.group g.stride (g.lastIdx+2) 0 m
    memLoad z g.addr 128=memLoad m g.addr 128 ∧ memLoad z (g.addr+32) 64=memLoad m (g.addr+32) 64 ∧
    memLoad z (g.group+8) 8=memLoad m (g.group+8) 8 ∧ memLoad z b 128=memLoad m b 128 := by
  intro z
  have kept := clearBoundaries_kept m g.group g.stride (g.lastIdx+2) 0
  have low := back.low inv.1.layout
  have sites {w : Range} (h : w∈boundaryWrites g.group g.stride (g.lastIdx+2) 0) :=
    boundaryWritesWithin (g:=g) low _ _ (by omega) h
  have frame {a : BitVec 64} {n : Nat} (lo : a.toNat+n/8≤Memory.userLimit)
      (apart : NumDisjoint (a,n/8) g.extent) : memLoad z a n=memLoad m a n := by
    apply kept.load_disj inj lo
    intro w hw
    have win := (sites hw).1
    exact ⟨Nat.le_trans win.2 low,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ win apart⟩
  obtain ⟨r,hr,_,part,_⟩ := inv.1.layout.slot_region slot
  have ml := Nat.le_trans part.2 (inv.1.regionsLow r hr)
  have apart := (back.apartMeta inv.1.layout slot).symm
  have first : Within (g.addr,16) (g.addr,40) := ⟨Nat.le_refl _,by dsimp; omega⟩
  have word := struct_sub ml (o:=32) (n:=8) (by decide)
  have eight : (g.group+8).toNat=g.group.toNat+8 :=
    toNat_add_small (c:=8) (by unfold Memory.userLimit at low; omega)
  refine ⟨frame (Nat.le_trans first.2 ml) (NumDisjoint.within first ⟨Nat.le_refl _,Nat.le_refl _⟩ apart),
    frame (Nat.le_trans word.2 ml) (NumDisjoint.within word ⟨Nat.le_refl _,Nat.le_refl _⟩ apart),?_,?_⟩
  · apply kept.load_disj inj (by change (g.group+8).toNat+1≤_; omega)
    intro w hw
    obtain ⟨win,start⟩ := sites hw
    exact ⟨Nat.le_trans win.2 low,.inl (by dsimp only; omega)⟩
  · obtain ⟨r,hr,_,win⟩ := back
    exact frame rd.1 (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ win (stack r hr))

end ProvableZdr.Mallocng.AllocSlot
