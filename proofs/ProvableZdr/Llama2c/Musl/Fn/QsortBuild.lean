import ProvableZdr.Llama2c.Musl.Fn.QsortForest

namespace ProvableZdr.Llama2c.Qsort
open SortTree

theorem leafGeometry {u : Tree} (h : u.rank ≤ 1) : u.endIdx=u.start+1 := by
  rcases Nat.eq_zero_or_pos u.rank with eq|positive
  · change u.start+size u.rank=_; rw [eq]; rfl
  · change u.start+size u.rank=_; rw [show u.rank=1 by omega]; rfl

theorem gapWhenSeparate {u earlier mask} (sh : Shape u earlier mask) (separate : mask % 4 ≠ 3) :
    u.rank≠0 ∧ ∀ a ∈ earlier, u.rank+1<a.rank := by
  have noPair := fun eq => separate ((adjacentBit sh).mpr eq)
  refine ⟨fun zero => ?_,?_⟩
  · obtain ⟨prev,rest,eq,r⟩ := sh.zero zero
    exact noPair ⟨prev,rest,eq,by omega⟩
  · cases sh.forest with
    | one _ _ => simp
    | @cons u prev rest m f adj lt =>
      have gap : u.rank+1<prev.rank := by
        have ne : prev.rank≠u.rank+1 := fun eq => noPair ⟨prev,rest,rfl,eq⟩
        omega
      intro a h; rcases List.mem_cons.mp h with rfl|older
      · exact gap
      · have := ranks f a older; omega

def newLeaf (u : Tree) : Tree := ⟨u.endIdx,if u.rank=1 then 0 else 1⟩

/-- Insert the next record as a singleton before the old list of trees.
In the rank-one case the low mask is doubled, otherwise it is shifted by rank minus one. -/
theorem appendLeaf {u earlier mask} (sh : Shape u earlier mask) (separate : mask % 4 ≠ 3) :
    let v := newLeaf u
    Shape v (u::earlier) (2^(u.rank-v.rank)*mask+1) ∧ v.endIdx=u.endIdx+1 := by
  obtain ⟨nz,gap⟩ := gapWhenSeparate sh separate
  let v := newLeaf u
  have lower : v.rank<u.rank := by dsimp [v,newLeaf]; split <;> omega
  have leaf : v.rank ≤ 1 := by dsimp [v,newLeaf]; split <;> omega
  have f := Forest.cons (t:=v) sh.forest rfl lower
  exact ⟨⟨f,List.pairwise_cons.mpr ⟨gap,sh.spacing⟩,sh.origin,fun zero => ⟨u,earlier,rfl,by
    change (if u.rank=1 then 0 else 1)=0 at zero; split at zero <;> omega⟩⟩,leafGeometry leaf⟩

def merged (u prev : Tree) : Tree := ⟨prev.start,u.rank+2⟩

theorem mergeGeometry {u prev : Tree} (adj : prev.endIdx=u.start) (next : prev.rank=u.rank+1) :
    let v := merged u prev
    v.left=prev ∧ v.right=u ∧ v.endIdx=u.endIdx+1 := by
  have loc : prev.start+size (u.rank+1)=u.start := by simpa only [Tree.endIdx,next] using adj
  constructor
  · cases prev; simp only [merged,Tree.left] at *; congr 1 <;> omega
  constructor
  · cases u; simp only [merged,Tree.right,Nat.add_sub_cancel] at *; congr 1 <;> omega
  · change prev.start+size (u.rank+2)=u.start+size u.rank+1
    rw [size_next]; omega

/-- Add the next record as the root of the two adjacent trees; this is the
branch selected by low mask bits 11. All fixed-size path buffers still suffice. -/
theorem mergePair {u earlier mask} (sh : Shape u earlier mask) (pair : mask % 4=3) (room : u.endIdx<32000) :
    ∃ prev rest, earlier=prev::rest ∧
      let v := merged u prev
      v.left=prev ∧ v.right=u ∧ v.endIdx=u.endIdx+1 ∧ Shape v rest (mask/4+1) := by
  obtain ⟨prev,rest,rfl,next⟩ := (adjacentBit sh).mp pair
  obtain ⟨pm,prevShape,adj,lt,eq⟩ := drop sh
  obtain ⟨left,right,end_⟩ := mergeGeometry adj next
  let v := merged u prev
  have rank : v.rank=u.rank+2 := rfl
  have allowed : v.rank≤21 := Nat.le_of_lt (fitsRank v (by change (merged u prev).endIdx ≤ 32000; omega))
  have combined : mask=2*pm+1 := by rw [eq,show prev.rank-u.rank=1 by omega,Nat.pow_one]
  have unique := List.pairwise_cons.mp sh.spacing
  have f : Forest 21 v rest (mask/4+1) := by
    cases prevShape.forest with
    | one _ _ =>
      rw [combined]; exact Forest.one _ allowed
    | @cons prev b others m older contiguous inc =>
      have gap := unique.1 b (.head others)
      have hi : v.rank<b.rank := by omega
      have forest := Forest.cons (t:=v) older contiguous hi
      have g : b.rank-prev.rank=1+(b.rank-v.rank) := by omega
      rw [combined,g,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
      have div4 (k : Nat) : (2*(2*k+1)+1)/4+1=k+1 := by omega
      rw [div4]; exact forest
  have edge : leftEdge v rest=0 := by cases rest <;> exact prevShape.origin
  exact ⟨prev,rest,rfl,left,right,end_,⟨f,unique.2,edge,by intro zero; change u.rank+2=0 at zero; omega⟩⟩

end ProvableZdr.Llama2c.Qsort
