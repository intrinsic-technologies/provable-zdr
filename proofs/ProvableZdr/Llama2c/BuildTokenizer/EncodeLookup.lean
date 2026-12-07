import ProvableZdr.Llama2c.BuildTokenizer.Data
import ProvableZdr.Llama2c.Musl.Fn.Qsort
import ProvableZdr.Llama2c.Musl.Fn.BsearchCall

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Calls.Tokenizer SortTree

/-- The key and ID in every sorted TokenIndex refer to the same original vocabulary record. -/
structure Sorted (m : KernelData) (base : BitVec 64) (src : Nat → Nat) : Prop where
  read : Readable m base 512000
  entry : ∀ i<32000, Bsearch.Operand m (cell base i) (piece (src i))
  id : ∀ i<32000, memLoad m (cell base i+8) 32=BitVec.ofNat 32 (src i)
  inside : ∀ i<32000, src i<32000
  covers : ∀ id<32000, ∃ i<32000, src i=id
  order : ∀ i j, i≤j → j<32000 → piece (src i)≤piece (src j)

private theorem coversPrefix {n : Nat} {f : Nat → Nat} (bound : ∀ i<n, f i<n)
    (inverse : ∃ g : Nat → Nat, ∀ i, g (f i)=i ∧ f (g i)=i) {j} (hj : j<n) : ∃ i<n, f i=j := by
  obtain ⟨g,inv⟩ := inverse
  let ys := (List.range n).map f
  have nodup : ys.Nodup := List.nodup_range.map f (fun a b diff eq => diff
    ((inv a).1.symm.trans ((congrArg g eq).trans (inv b).1)))
  by_cases mem : j∈ys
  · obtain ⟨i,hi,hit⟩ := List.mem_map.mp mem
    exact ⟨i,List.mem_range.mp hi,hit⟩
  · have nodup' : (j::ys).Nodup := List.nodup_cons.mpr ⟨mem,nodup⟩
    have subset : j::ys ⊆ List.range n := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact List.mem_range.mpr hj
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        exact List.mem_range.mpr (bound i (List.mem_range.mp hi))
    have tooMany := nodup'.length_le_of_subset subset
    simp [ys] at tooMany
    omega

/-- Sorting copies the four ID bytes at offset 8 in the same permutation as the pointer at offset 0. -/
theorem afterSort {c : Qsort.Release} {m src} (sorted : Qsort.Records c m src)
    (keys : c.keys=piece)
    (ids : ∀ i<32000, memLoad c.mem (cell (Qsort.header c.toCall).base i+8) 32=BitVec.ofNat 32 i) :
    Sorted m (Qsort.header c.toCall).base src := by
  refine ⟨sorted.vocab.read,?_,?_,sorted.inside,fun _ hj => coversPrefix sorted.inside sorted.inverse hj,?_⟩
  · intro i hi; simpa only [keys,Function.comp_apply] using sorted.vocab.element i hi
  · intro i hi
    refine (memLoad_congr ?_).trans (ids (src i) (sorted.inside i hi))
    intro b hb
    change b<4 at hb
    have byte := sorted.copies i hi (8+b) (by omega)
    rw [BitVec.ofNat_add,←BitVec.add_assoc,←BitVec.add_assoc] at byte
    exact byte
  · simpa only [keys] using sorted.sorted

theorem viewCell (t : Bsearch.TableView) (i : Nat) : t.cell i=cell t.base i := by
  unfold Bsearch.TableView.cell cell
  change BitVec.ofNat 64 i*BitVec.ofNat 64 16+t.base=_
  rw [←BitVec.ofNat_mul,Nat.mul_comm,BitVec.add_comm]

theorem Sorted.cellNat {m p src i} (d : Sorted m p src) (hi : i<32000) : (cell p i).toNat=p.toNat+16*i :=
  toNat_add_ofNat d.read.1 (by omega)

theorem Sorted.idRead {m p src i} (d : Sorted m p src) (hi : i<32000) : Readable m (cell p i+8) 4 := by
  have cell_ := d.cellNat hi
  have low := d.read.1
  have off := toNat_add_ofNat (a:=cell p i) (n:=16) (by omega) (by decide : 8<16)
  change (cell p i+8).toNat=_ at off
  apply d.read.sub <;> omega

/-- Exit alternatives of each inlined str_lookup. The matching ID is taken
    from offset 8 in the actual store returned by bsearch. -/
def Lookup (m : KernelData) (value : BitVec 64) (key : List UInt8) : Prop :=
  (value=0 ∧ ∀ i<32000, key≠piece i) ∨
  (value≠0 ∧ Readable m (value+8) 4 ∧ ∃ i<32000, key=piece i ∧ memLoad m (value+8) 32=BitVec.ofNat 32 i)

theorem searchResult {c : Bsearch.SearchCall} {o src} (out : Bsearch.searchSpec.post c o)
    (sorted : Sorted c.mem c.view.base src) (base : c.view.base≠0) (size : c.view.size=32000)
    (words : ∀ i<32000, c.view.words i=piece (src i))
    (away : ∀ i<32000, ∀ r∈c.footprint, Apart c.mem (cell c.view.base i+8) 4 r.1 r.2) :
    Lookup o.store (word o.values 0) c.key := by
  rcases out.2.1 with ⟨zero,absent⟩|⟨j,_,hj,hit,key⟩
  · refine .inl ⟨zero,?_⟩
    intro id hi eq
    obtain ⟨j,hj,idEq⟩ := sorted.covers id hi
    exact absent j (Nat.zero_le j) (by omega) (eq.trans ((words j hj) ▸ congrArg piece idEq.symm))
  · have hi : j<32000 := by omega
    rw [viewCell] at hit
    have addr := sorted.cellNat hi
    have pos : c.view.base.toNat≠0 := fun eq => base (BitVec.eq_of_toNat_eq eq)
    have nonzero : cell c.view.base j≠0 := by intro z; rw [z] at addr; change 0=_ at addr; omega
    have read := sorted.idRead hi
    have id := (out.2.2.load (n:=32) read.1 (away j hi)).trans (sorted.id j hi)
    rw [hit]
    exact .inr ⟨nonzero,out.2.2.readable read,src j,sorted.inside j hi,key.trans (words j hi),id⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
