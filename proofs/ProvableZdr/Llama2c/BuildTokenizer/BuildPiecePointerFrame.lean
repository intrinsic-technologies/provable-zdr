import ProvableZdr.Llama2c.BuildTokenizer.BuildPieceRead
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordRanges

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng Calls.Tokenizer
open Basic.Frame (Mapped Survives)
set_option maxRecDepth 6000

theorem cellWithin {t : Tables} {H m E j} (inv : HeapInv E m H) (own : (t.vocab,256000)∈H.allocs)
    (hj : j<32000) : Within (t.cell j,8) (t.vocab,256000) := by
  have addr : (t.cell j).toNat=t.vocab.toNat+8*j := toNat_add_ofNat (FileHeap.allocationAccess inv own).1.1 (by omega : 8*j<256000)
  unfold Within; dsimp only; rw [addr]; omega

theorem scoreWithin {t : Tables} {H m E j} (inv : HeapInv E m H) (own : (t.scores,128000)∈H.allocs)
    (hj : j<32000) : Within (t.score j,4) (t.scores,128000) := by
  have addr : (t.score j).toNat=t.scores.toNat+4*j := toNat_add_ofNat (FileHeap.allocationAccess inv own).1.1 (by omega : 4*j<128000)
  unfold Within; dsimp only; rw [addr]; omega

/-- Writing the current cell preserves all earlier cells, pieces and scores,
    including the current score needed after the following fread. -/
theorem pointerFrame {t H m E i k} (inv : HeapInv E m H) (inj : AllInjective m)
    (old : Records t H m i) (inside : i<32000) (fr : KeptBytes m k [(t.cell i,8)]) :
    Records t H k i ∧ (∀ j<i,t.ptr k j=t.ptr m j) ∧ memLoad k (t.score i) 32=memLoad m (t.score i) 32 := by
  have self (a : Range) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have sub := cellWithin inv old.vocab inside
  have vocab := (FileHeap.allocationAccess inv old.vocab).1
  have cell (j : Nat) (hj : j<32000) : (t.cell j).toNat=t.vocab.toNat+8*j :=
    toNat_add_ofNat vocab.1 (by omega : 8*j<256000)
  have apart {a n y} (own : (a,n)∈H.allocs) (range : Within y (a,n)) (ne : (a,n)≠(t.vocab,256000)) :
      Apart m y.1 y.2 (t.cell i) 8 :=
    inj.apart (Nat.le_trans range.2 (FileHeap.allocationAccess inv own).1.1) (Nat.le_trans sub.2 vocab.1)
      (NumDisjoint.within range sub (apartMembers (Calloc.allocs_disjoint inv) own old.vocab ne))
  have score (j : Nat) (hj : j<32000) : Apart m (t.score j) 4 (t.cell i) 8 :=
    apart old.scores (scoreWithin inv old.scores hj) (fun eq => (by decide : (128000:Nat)≠256000) (congrArg Prod.snd eq))
  have earlier (j : Nat) (hj : j<i) : Apart m (t.cell j) 8 (t.cell i) 8 := by
    apply inj.apart (Nat.le_trans (cellWithin inv old.vocab (by omega : j<32000)).2 vocab.1) (Nat.le_trans sub.2 vocab.1)
    left; change (t.cell j).toNat+8≤(t.cell i).toNat; rw [cell j (by omega),cell i inside]; omega
  have room : RecordsApart t m i [(t.cell i,8)] := by
    constructor
    · intro j hj w hw; obtain rfl := List.mem_singleton.mp hw; exact earlier j hj
    · intro j hj w hw; obtain rfl := List.mem_singleton.mp hw; exact score j (by omega)
    · intro j hj w hw; obtain rfl := List.mem_singleton.mp hw
      have small : (piece j).length≤27 := (pieceSize j (by omega)).2.1
      exact apart (old.entries j hj).owned (self _) (fun eq => by
        have bad := congrArg Prod.snd eq; change (piece j).length+1=256000 at bad; omega)
  refine ⟨old.acrossWrites inv (Survives.ofKeptBytes fr) room,?_,?_⟩
  · intro j hj
    exact fr.load (old.operand inv hj).ptr.1 (room.pointer j hj)
  · apply fr.load (Nat.le_trans (scoreWithin inv old.scores inside).2 (FileHeap.allocationAccess inv old.scores).1.1)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact score i inside

end ProvableZdr.Llama2c.BuildTokenizer.Build
