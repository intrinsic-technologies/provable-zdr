import ProvableZdr.Llama2c.Musl.Fn.TrinkleRotation

namespace ProvableZdr.Llama2c.Qsort
open Sift (pathIndex)

/-- Index in the order in which cycle visits its pointer array. Sift and
trinkle record selected indices in reverse chronological order. -/
def position (p : List Nat) (i : Nat) := p.reverse.idxOf i

theorem position_lt {p : List Nat} {i : Nat} (hi : i ∈ p) : position p i < p.length := by
  simpa only [position,List.length_reverse] using List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hi)

theorem atPosition {p : List Nat} {i : Nat} (hi : i ∈ p) : pathIndex p (position p i) = i := by
  exact (Trinkle.pathIndex_eq (position_lt hi)).trans (List.getElem_idxOf _)

theorem positionAt {p : List Nat} (unique : p.Nodup) {j : Nat} (hj : j < p.length) :
    position p (pathIndex p j) = j := by
  have member := Trinkle.pathIndex_mem hj
  have at_ := atPosition member
  exact Classical.byContradiction fun h => Trinkle.pathIndex_ne unique (position_lt member) hj h at_

def nextOnPath (n j : Nat) := if j+1<n then j+1 else 0
def prevOnPath (n j : Nat) := if j=0 then n-1 else j-1

private def reindex (p : List Nat) (step : Nat → Nat → Nat) (i : Nat) :=
  if i ∈ p then pathIndex p (step p.length (position p i)) else i

/-- The source index of the record copied into cell i by a path rotation. -/
def sourceIndex (p : List Nat) := reindex p nextOnPath
def inverseIndex (p : List Nat) := reindex p prevOnPath

theorem sourceAt {p : List Nat} (unique : p.Nodup) {j : Nat} (hj : j < p.length) :
    sourceIndex p (pathIndex p j) = pathIndex p (nextOnPath p.length j) := by
  simp only [sourceIndex,reindex,Trinkle.pathIndex_mem hj,↓reduceIte,positionAt unique hj]

theorem sourceOutside {p : List Nat} {i : Nat} (hi : i ∉ p) : sourceIndex p i = i := by
  simp only [sourceIndex,reindex,hi,↓reduceIte]

theorem sourceMem {p : List Nat} {i : Nat} (hi : i ∈ p) : sourceIndex p i ∈ p := by
  simp only [sourceIndex,reindex,hi,↓reduceIte]
  apply Trinkle.pathIndex_mem
  have := position_lt hi; unfold nextOnPath; split <;> omega

theorem sourceBound {p : List Nat} {n i : Nat} (covered : ∀ j ∈ p, j<n) (hi : i<n) :
    sourceIndex p i < n := by
  by_cases mem : i ∈ p
  · exact covered _ (sourceMem mem)
  · rw [sourceOutside mem]; exact hi

/-- The record mapping is a permutation even for an empty or singleton path. -/
theorem rotationInverses {p : List Nat} (unique : p.Nodup) (i : Nat) :
    inverseIndex p (sourceIndex p i) = i ∧ sourceIndex p (inverseIndex p i) = i := by
  by_cases hi : i ∈ p
  · let j := position p i
    have hj : j < p.length := position_lt hi
    have at_ : pathIndex p j=i := atPosition hi
    have n : nextOnPath p.length j < p.length := by unfold nextOnPath; split <;> omega
    have b : prevOnPath p.length j < p.length := by unfold prevOnPath; split <;> omega
    have left : prevOnPath p.length (nextOnPath p.length j) = j := by
      unfold prevOnPath nextOnPath; split <;> split <;> omega
    have right : nextOnPath p.length (prevOnPath p.length j) = j := by
      unfold nextOnPath prevOnPath; split <;> split <;> omega
    have inv (k : Nat) (hk : k < p.length) :
        inverseIndex p (pathIndex p k)=pathIndex p (prevOnPath p.length k) := by
      simp only [inverseIndex,reindex,Trinkle.pathIndex_mem hk,↓reduceIte,positionAt unique hk]
    rw [←at_,sourceAt unique hj,inv _ n,left,inv _ hj,sourceAt unique b,right]
    exact ⟨rfl,rfl⟩
  · simp only [sourceIndex,inverseIndex,reindex,hi,↓reduceIte,and_self]

end ProvableZdr.Llama2c.Qsort
