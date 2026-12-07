import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordReturn
import ProvableZdr.Llama2c.BuildTokenizer.RecordFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng Calls.Tokenizer
open Basic.Frame (freadWrites)

/-- The actual writes of a record read can target the current score cell,
    the caller's length word, or a separately allocated new piece. -/
inductive RecordTarget (c : Call) (t : Tables) (H : HeapState) (i : Nat) : Prop
  | score (dst : Fread.dst c=t.score i) (size : (Fread.size c).toNat=4)
  | length (sub : Within (Fread.dst c,(Fread.size c).toNat) (windowRange c.rsp 2208 1112))
  | piece {p n} (own : (p,n)∈H.allocs) (sub : Within (Fread.dst c,(Fread.size c).toNat) (p,n))
      (small : n≤28) (fresh : ∀ j<i, t.ptr c.mem j≠p)

/-- The stack scratch, errno and FILE cannot alias any distinct live
    allocation. Only the field-specific destination still needs a check. -/
theorem EnteredItem.apartAllocation {e pages H caller c keep pos left a n y}
    (g : EnteredItem e pages H caller c keep pos left) (own : (a,n)∈H.allocs) (sub : Within y (a,n))
    (other : (a,n)≠(Fread.fp c,allocationBytes))
    (dst : NumDisjoint y (Fread.dst c,(Fread.size c).toNat)) :
    ∀ w∈freadWrites c, Apart c.mem y.1 y.2 w.1 w.2 := by
  have inv := g.heap.inv
  have file := (g.file.streams.heapFiles ⟨Fread.fp c,.tokenizer⟩ List.mem_cons_self).2.1
  have self (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  intro w hw
  apply g.window.injective.apart (Nat.le_trans sub.2 (FileHeap.allocationAccess inv own).1.1) (g.safeWrites w hw).1
  simp only [freadWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact NumDisjoint.within sub (HeapHere.within g.window ⟨256,by decide,by change 256≤256+1112; decide,rfl⟩)
      (alloc_foreign inv own g.layout.stackForeign)
  · exact NumDisjoint.within sub (self _) (apartMembers (Calloc.allocs_disjoint inv) own file other)
  · exact dst
  · have err : Musl.errnoSlotOf c.args c.mem=errnoAddr e.tp := by
      change Musl.errnoSlot c.mem (word c.args 53)=errnoAddr e.tp
      unfold Musl.errnoSlot errnoAddr; rw [g.fs,g.heap.errno.2.1]
    rw [err]
    have fixed : FileHeap.Foreign e.env (errnoAddr e.tp) 4 := by
      rw [g.layout.tpEq]; exact ⟨_,g.layout.dataSeg,by decide,by decide⟩
    exact NumDisjoint.within sub (self _) (alloc_foreign inv own fixed)

theorem EnteredItem.prefixApart {e pages H caller c keep pos left t i}
    (g : EnteredItem e pages H caller c keep pos left) (old : Records t H c.mem i)
    (inside : i<32000) (target : RecordTarget c t H i) : RecordsApart t c.mem i (freadWrites c) := by
  have inv := g.heap.inv
  have rows := Calloc.allocs_disjoint inv
  have score (j : Nat) (hj : j<32000) : Within (t.score j,4) (t.scores,128000) := by
    have addr : (t.score j).toNat=t.scores.toNat+4*j := toNat_add_ofNat (FileHeap.allocationAccess inv old.scores).1.1 (by omega : 4*j<128000)
    unfold Within; dsimp only; rw [addr]; omega
  have cell (j : Nat) (hj : j<32000) : Within (t.cell j,8) (t.vocab,256000) := by
    have addr : (t.cell j).toNat=t.vocab.toNat+8*j := toNat_add_ofNat (FileHeap.allocationAccess inv old.vocab).1.1 (by omega : 8*j<256000)
    unfold Within; dsimp only; rw [addr]; omega
  have onStack {a n y} (own : (a,n)∈H.allocs) (sub : Within y (a,n))
      (inStack : Within (Fread.dst c,(Fread.size c).toNat) (windowRange c.rsp 2208 1112)) :=
    NumDisjoint.within sub inStack (alloc_foreign inv own g.layout.stackForeign)
  have separate {a n b k y} (own : (a,n)∈H.allocs) (sub : Within y (a,n))
      (new_ : (b,k)∈H.allocs) (to_ : Within (Fread.dst c,(Fread.size c).toNat) (b,k)) (ne : (a,n)≠(b,k)) :=
    NumDisjoint.within sub to_ (apartMembers rows own new_ ne)
  have bySize {a n b k} (ne : n≠k) : ((a,n) : Range)≠(b,k) := fun eq => ne (congrArg Prod.snd eq)
  constructor
  · intro j hj
    have sub := cell j (by omega)
    apply g.apartAllocation old.vocab sub (bySize (by decide : 256000≠allocationBytes))
    cases target with
    | score d s => exact separate old.vocab sub old.scores (d ▸ s ▸ score i inside) (bySize (by decide))
    | length st => exact onStack old.vocab sub st
    | piece own dst small _ => exact separate old.vocab sub own dst (bySize (by omega))
  · intro j hj
    have sub := score j (by omega)
    apply g.apartAllocation old.scores sub (bySize (by decide : 128000≠allocationBytes))
    cases target with
    | score d s =>
      rw [d,s]
      left
      have addr (k : Nat) (hk : k<32000) : (t.score k).toNat=t.scores.toNat+4*k :=
        toNat_add_ofNat (FileHeap.allocationAccess inv old.scores).1.1 (by omega : 4*k<128000)
      change (t.score j).toNat+4≤(t.score i).toNat
      rw [addr j (by omega),addr i inside]; omega
    | length st => exact onStack old.scores sub st
    | piece own dst small _ => exact separate old.scores sub own dst (bySize (by omega))
  · intro j hj
    have own := (old.entries j hj).owned
    have sub : Within (t.ptr c.mem j,(piece j).length+1) (t.ptr c.mem j,(piece j).length+1) := ⟨Nat.le_refl _,Nat.le_refl _⟩
    have cap : (piece j).length≤27 := (pieceSize j (by omega)).2.1
    apply g.apartAllocation own sub (bySize (by change (piece j).length+1≠1264; omega))
    cases target with
    | score d s => exact separate own sub old.scores (d ▸ s ▸ score i inside) (bySize (by omega))
    | length st => exact onStack own sub st
    | piece new_ dst _ fresh => exact separate own sub new_ dst (fun eq => fresh j hj (congrArg Prod.fst eq))

end ProvableZdr.Llama2c.BuildTokenizer.Build
