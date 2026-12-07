import ProvableZdr.Llama2c.Musl.Fn.QsortRepairData

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- A nested CALL can change the array and the stack below the caller's loop
RSP. The mask and rank/head spills above it are still live on return. -/
def childWrites (c : Call) : List Range := [(bottom c,1400),((header c).base,512000)]

def childWrite (c : Call) (p : List Nat) (r : Range) :=
  ((bottom c).toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(bottom c).toNat+1400) ∨
  ∃ j ∈ p, r=(cell (header c).base j,16)

theorem childRotation {c keys L src m out W p} (s : Stack c) (st : ArrayState c keys L m src)
    (uniq : p.Nodup) (valid : ∀ i ∈ p, i<32000) (frame : KeptBytes m out W)
    (sites : ∀ r ∈ W, childWrite c p r)
    (bytes : ∀ k < p.length, ∀ b < 16,
      memByte out (cell (header c).base (Sift.pathIndex p k)+BitVec.ofNat 64 b)=
      memByte m (cell (header c).base (Sift.pathIndex p (nextOnPath p.length k))+BitVec.ofNat 64 b)) :
    ArrayState c keys L out (src ∘ sourceIndex p) ∧ KeptBytes m out (childWrites c) := by
  have general (r : Range) (hr : r ∈ W) : pathWrite c p r := by
    rcases sites r hr with ⟨lo,hi⟩|rec
    · exact Or.inl ⟨lo,by omega⟩
    · exact Or.inr rec
  have whole := rotationFrame s st.vocab valid frame general
  have moves := rotationCopies s st.vocab (AllInjective.of_space st.frame.space s.injective) uniq valid frame general bytes
  have vocab := st.vocab.afterCopies s whole (fun _ => sourceBound valid) moves
  have limit : (bottom c).toNat+1400≤Memory.userLimit := by have := s.write.1; omega
  have child := (KeptBytes.refl m (childWrites c)).absorb frame (by
    intro r hr
    rcases sites r hr with ⟨lo,hi⟩|⟨j,hj,rfl⟩
    · exact ⟨_,.head _,lo,hi,limit⟩
    · have ok := valid j hj
      have pos := st.vocab.cellNat ok
      exact ⟨_,.tail _ (.head _),show (header c).base.toNat≤(cell (header c).base j).toNat by omega,
        show (cell (header c).base j).toNat+16≤(header c).base.toNat+512000 by omega,st.vocab.read.1⟩)
  have loops := (KeptBytes.refl m (loopWrites c)).absorb child (by
    intro r hr
    simp only [childWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨_,.head _,Nat.le_refl _,Nat.le_refl _,limit⟩
    · exact ⟨_,.tail _ (.tail _ (.head _)),Nat.le_refl _,Nat.le_refl _,st.vocab.read.1⟩)
  exact ⟨st.afterRotation s uniq valid whole loops moves vocab,child⟩

theorem composeChild {c keys L m mid out} (s : Stack c) (d : Vocab c m keys L)
    (h : KeptBytes m mid (childWrites c)) (g : KeptBytes mid out (childWrites c)) :
    KeptBytes m out (childWrites c) := by
  apply h.absorb g
  intro r hr
  refine ⟨r,hr,Nat.le_refl _,Nat.le_refl _,?_⟩
  simp only [childWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · have := s.write.1; dsimp only; omega
  · exact d.read.1

theorem childSpills {c u keys L m out} (s : Stack c) (d : Vocab c m keys L) (inj : AllInjective m)
    (spill : Spills (header c) u m) (frame : KeptBytes m out (childWrites c)) :
    Spills (header c) u out := by
  apply spill.keep inj frame
  intro r hr
  have a : ((header c).sp+44).toNat=(bottom c).toNat+1444 := by
    rw [show (header c).sp+44=stackAt c 1444 from headerAt c 44,s.offset (by decide)]
  have b : ((header c).sp+32).toNat=(bottom c).toNat+1432 := by
    rw [show (header c).sp+32=stackAt c 1432 from headerAt c 32,s.offset (by decide)]
  have cap := s.write.1
  have sep : (header c).base.toNat+512000≤(bottom c).toNat ∨ (bottom c).toNat+2296≤(header c).base.toNat := d.away
  simp only [childWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> dsimp only [NumDisjoint] <;> have := d.read.1 <;> omega

end ProvableZdr.Llama2c.Qsort
