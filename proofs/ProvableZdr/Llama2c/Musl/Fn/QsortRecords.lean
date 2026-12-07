import ProvableZdr.Llama2c.Musl.Fn.QsortPermutation
import ProvableZdr.Llama2c.Musl.Fn.QsortData

namespace ProvableZdr.Llama2c.Qsort
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img SortTree

def scratchWrite (c : Call) (r : Range) :=
  (bottom c).toNat ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ (bottom c).toNat+2288

def pathWrite (c : Call) (p : List Nat) (r : Range) :=
  scratchWrite c r ∨ ∃ j ∈ p, r=(cell (header c).base j,16)

def sortWrites (c : Call) : List Range := [(bottom c,2288),((header c).base,512000)]

/-- All sixteen bytes of the record follow the same permutation, including
the id and padding after the token pointer. -/
def Copies (c : Call) (m out : KernelData) (src : Nat → Nat) :=
  ∀ i < 32000, ∀ b < 16, memByte out (cell (header c).base i+BitVec.ofNat 64 b) =
    memByte m (cell (header c).base (src i)+BitVec.ofNat 64 b)

theorem Copies.trans {c m₀ m₁ m₂ f g} (first : Copies c m₀ m₁ f) (second : Copies c m₁ m₂ g)
    (inside : ∀ i < 32000, g i < 32000) : Copies c m₀ m₂ (f ∘ g) :=
  fun i hi b hb => (second i hi b hb).trans (first (g i) (inside i hi) b hb)

theorem Copies.pointer {c m out f} (copies : Copies c m out f) {i} (hi : i < 32000) :
    memLoad out (cell (header c).base i) 64 = memLoad m (cell (header c).base (f i)) 64 := by
  apply memLoad_congr
  intro j hj
  exact copies i hi j (by change j<8 at hj; omega)

theorem rotationFrame {c m out keys L p W} (s : Stack c) (d : Vocab c m keys L)
    (range : ∀ j ∈ p, j<32000) (frame : KeptBytes m out W) (writes : ∀ r ∈ W, pathWrite c p r) :
    KeptBytes m out (sortWrites c) := by
  apply (KeptBytes.refl m (sortWrites c)).absorb frame
  intro r hr
  rcases writes r hr with h | ⟨j,hj,rfl⟩
  · exact ⟨_,.head _,h.1,h.2,s.write.1⟩
  · have valid := range j hj
    have loc := d.cellNat valid
    exact ⟨_,.tail _ (.head _),show (header c).base.toNat ≤ (cell (header c).base j).toNat by omega,
      show (cell (header c).base j).toNat+16 ≤ (header c).base.toNat+512000 by omega,d.read.1⟩

theorem rotationCopies {c m out keys L p W} (s : Stack c) (d : Vocab c m keys L) (inj : AllInjective m)
    (unique : p.Nodup) (range : ∀ j ∈ p, j<32000) (frame : KeptBytes m out W)
    (writes : ∀ r ∈ W, pathWrite c p r)
    (rot : ∀ k < p.length, ∀ b < 16,
      memByte out (cell (header c).base (Sift.pathIndex p k)+BitVec.ofNat 64 b) =
      memByte m (cell (header c).base (Sift.pathIndex p (nextOnPath p.length k))+BitVec.ofNat 64 b)) :
    Copies c m out (sourceIndex p) := by
  intro i hi b hb
  by_cases moved : i ∈ p
  · have idx := position_lt moved
    have old := rot (position p i) idx b hb
    have src := sourceAt unique idx
    rw [atPosition moved] at old src
    rw [src]; exact old
  rw [sourceOutside moved]
  let base := (header c).base
  have iAddr := d.cellNat hi
  have loc := toNat_add_ofNat (d.cellRead hi).1 hb
  have bound := (d.cellRead hi).1
  apply frame.bytes _ (by omega)
  intro r hr
  rcases writes r hr with scratch | ⟨j,hj,rfl⟩
  · have ⟨start,stop⟩ := scratch
    have low := s.write.1
    have sep : base.toNat+512000 ≤ (bottom c).toNat ∨ (bottom c).toNat+2296 ≤ base.toNat := d.away
    apply inj.apart (by omega) (by omega)
    change (cell base i+BitVec.ofNat 64 b).toNat+1 ≤ r.1.toNat ∨ r.1.toNat+r.2 ≤ (cell base i+BitVec.ofNat 64 b).toNat
    change (cell base i).toNat=base.toNat+16*i at iAddr
    change (cell base i+BitVec.ofNat 64 b).toNat=(cell base i).toNat+b at loc
    omega
  · have jAddr := d.cellNat (range j hj)
    have ne : i ≠ j := fun eq => moved (eq ▸ hj)
    apply inj.apart (by omega) (d.cellRead (range j hj)).1
    change (cell (header c).base i+BitVec.ofNat 64 b).toNat+1 ≤ (cell (header c).base j).toNat ∨
      (cell (header c).base j).toNat + 16 ≤ (cell (header c).base i+BitVec.ofNat 64 b).toNat
    omega

end ProvableZdr.Llama2c.Qsort
