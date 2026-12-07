import ProvableZdr.Llama2c.Musl.Fn.QsortTerminal

namespace ProvableZdr.Llama2c.Qsort
open SortTree

/-- Both index rotations stay inside the active prefix. With heap children
and ordered predecessors, the returned forest is a sequence of ordered heaps. -/
structure RepairOrder (a : Keys) (u : Tree) (rest : List Tree) (trust : Bool) (p q : List Nat) : Prop where
  inside : ∀ i<u.endIdx, sourceIndex p (sourceIndex q i)<u.endIdx
  outside : ∀ i, u.endIdx≤i → sourceIndex p (sourceIndex q i)=i
  ordered : ∀ {n m}, Forest n u rest m → Children a u → (trust=true → Heap a u) → RootOrder a rest →
    RootOrder ((a ∘ sourceIndex p) ∘ sourceIndex q) (u::rest)

private theorem halted {t u earlier trust path last out} (tr : Trinkle.Trace t u earlier trust path last out false) :
    Trinkle.Halt t u trust earlier := by
  generalize eq : false=repair at tr
  cases tr with
  | stop why _ => exact why
  | move _ _ _ rest => subst repair; exact False.elim (Bool.false_ne_true rest.noRepair.1)

theorem directOrder {rc : Trinkle.TrinkleCall}
    (trace : Trinkle.Trace rc.table rc.root rc.earlier rc.trust [rc.root.root] rc.root [rc.root.root] false) :
    RepairOrder rc.words rc.root rc.earlier rc.trust [] [] := by
  have id_ : sourceIndex []=id := funext fun _ => sourceOutside (by simp)
  refine ⟨fun i hi => by simpa only [id_,id_eq] using hi,fun _ _ => by rw [id_]; rfl,?_⟩
  intro n m forest children trusted older
  simp only [id_,Function.comp_id]
  have tr := trace.noRepair.1
  have h := trusted tr
  have halt := halted trace
  have lim (br : 2≤rc.root.rank) := And.intro (h.top (leftIn br (rootIn _))) (h.top (rightIn br (rootIn _)))
  have term : Terminal rc.words rc.words (rc.words rc.root.root) rc.root :=
    ⟨fun _ => h,List.le_refl _,lim,fun _ bound => bound.1⟩
  exact .cons h older (haltOrder halt term older)

theorem repairedOrder {rc : Trinkle.TrinkleCall} {last leaf p q v mid}
    (trace : Trinkle.Trace rc.table rc.root rc.earlier rc.trust [rc.root.root] last p true)
    (tree : Path last leaf q) (walk : Sift.Descent (rc.siftCall last v mid).table last leaf) :
    RepairOrder rc.words rc.root rc.earlier rc.trust p q := by
  obtain ⟨tail,xs,vis,eq⟩ := visitOfTrace trace rfl
  simp only [List.append_nil] at eq
  have rev : p.reverse=xs := by rw [eq,List.reverse_reverse]
  have unique := (trace.bounds (Nat.le_refl _) (by simp) (fun i hi => by
    rw [List.mem_singleton.mp hi]; exact ⟨Nat.le_refl _,rc.root.root_inside.2⟩)).2.1
  have range (i) (mem : i∈p) := vis.range.2 i (rev ▸ List.mem_reverse.mpr mem)
  have qr (i) (mem : i∈q) : i<rc.root.endIdx := Nat.lt_of_lt_of_le (pathInside tree mem).2 vis.range.1
  have along := alongRotation (a:=rc.words) unique
  obtain ⟨ys,head⟩ := vis.head
  have start : Sift.pathIndex p 0=rc.root.root := by simp [Sift.pathIndex,rev,head]
  rw [rev,start] at along
  have outside (i) (far : ¬InTree last i) : sourceIndex q i=i :=
    sourceOutside (fun h => far (pathInside tree h))
  refine ⟨fun i hi => sourceBound (fun j hj => (range j hj).2) (sourceBound qr hi),?_,?_⟩
  · intro i hi
    rw [sourceOutside (fun mem => Nat.not_lt_of_ge hi (qr _ mem)),sourceOutside (fun mem => Nat.not_lt_of_ge hi (range _ mem).2)]
  · intro n mask forest children trusted older
    have term := afterTailSift tree walk (vis.endKey along) (fun i hi => (range i hi).1) (vis.children children older)
    apply (visitOrder vis along (b:=((rc.words ∘ sourceIndex p) ∘ sourceIndex q)) ?_ ?_ term forest children
      (fun h => ⟨trusted h,rfl⟩) older).1
    · intro i _ off far
      change rc.words (sourceIndex p (sourceIndex q i))=_
      rw [outside _ far,sourceOutside (fun h => off (rev ▸ List.mem_reverse.mpr h))]
      rfl
    · intro i far; exact congrArg (rc.words ∘ sourceIndex p) (outside _ far)

end ProvableZdr.Llama2c.Qsort
