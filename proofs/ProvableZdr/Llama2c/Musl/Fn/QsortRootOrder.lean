import ProvableZdr.Llama2c.Musl.Fn.QsortSiftOrder
import ProvableZdr.Llama2c.Musl.Fn.TrinkleWalk

namespace ProvableZdr.Llama2c.Qsort
open SortTree

/-- Trees are listed from right to left. Each root dominates all earlier roots. -/
inductive RootOrder (a : Keys) : List Tree → Prop where
  | nil : RootOrder a []
  | cons {u rest} : Heap a u → RootOrder a rest → (∀ v ∈ rest, a v.root≤a u.root) → RootOrder a (u::rest)

theorem RootOrder.parts {a u rest} (h : RootOrder a (u::rest)) :
    Heap a u ∧ RootOrder a rest ∧ ∀ v ∈ rest, a v.root≤a u.root := by cases h; exact ⟨‹_›,‹_›,‹_›⟩

theorem RootOrder.heap {a rest} (h : RootOrder a rest) {v} (mem : v∈rest) : Heap a v := by
  induction h with
  | nil => cases mem
  | cons heap _ _ ih => rcases List.mem_cons.mp mem with rfl|old; exact heap; exact ih old

theorem RootOrder.congr {a b rest} (h : RootOrder a rest) (same : ∀ v ∈ rest, ∀ i, InTree v i → b i=a i) :
    RootOrder b rest := by
  induction h with
  | nil => exact .nil
  | @cons u rest heap _ dom ih =>
    refine .cons (heap.congr (same _ (.head _))) (ih (fun v hv => same v (.tail _ hv))) ?_
    intro v hv; rw [same _ (.tail _ hv) _ (rootIn _),same _ (.head _) _ (rootIn _)]
    exact dom v hv

theorem earlierEnd {n u rest mask} (f : Forest n u rest mask) : ∀ v ∈ rest, v.endIdx≤u.start := by
  induction f with
  | one => simp
  | @cons u prev rest m f adj _ ih =>
    intro v hv; rcases List.mem_cons.mp hv with rfl|h
    · omega
    · have := ih v h; have := prev.root_inside; omega

/-- The predecessor trace lists the visited roots in their comparison order.
The last root and its remaining predecessors are the arguments at the stop test. -/
inductive Visit (t : Trinkle.Table) : Tree → List Tree → Bool → Tree → List Tree → List Nat → Prop where
  | stop {u rest trust} : Trinkle.Halt t u trust rest → Visit t u rest trust u rest [u.root]
  | move {u prev rest trust last tail xs} : prev.endIdx=u.start → Trinkle.CanAdvance t u prev trust →
      Visit t prev rest false last tail xs → Visit t u (prev::rest) trust last tail (u.root::xs)

theorem visitOfTrace {t u rest trust path last out repair} (trace : Trinkle.Trace t u rest trust path last out repair)
    {pending} (first : path=u.root::pending) :
    ∃ tail xs, Visit t u rest trust last tail xs ∧ out=xs.reverse++pending := by
  induction trace generalizing pending with
  | stop halt _ => exact ⟨_,_,.stop halt,first⟩
  | @move u prev rest trust path last out repair adj _ go walk ih =>
    obtain ⟨tail,xs,visited,eq⟩ := ih rfl
    refine ⟨tail,_,.move adj go visited,?_⟩
    rw [eq,first,List.reverse_cons,List.append_assoc]; rfl

theorem Visit.head {t u rest trust last tail xs} (v : Visit t u rest trust last tail xs) :
    ∃ ys, xs=u.root::ys := by cases v <;> exact ⟨_,rfl⟩

theorem Visit.range {t u rest trust last tail xs} (v : Visit t u rest trust last tail xs) :
    last.endIdx≤u.endIdx ∧ ∀ i ∈ xs, last.root≤i ∧ i<u.endIdx := by
  induction v with
  | @stop u rest trust _ =>
    refine ⟨Nat.le_refl _,?_⟩
    intro i hi; rw [List.mem_singleton.mp hi]; exact ⟨Nat.le_refl _,u.root_inside.2⟩
  | @move u prev rest trust last tail xs adj go vis ih =>
    have ru := u.root_inside
    have rl := last.root_inside
    refine ⟨by omega,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|h
    · exact ⟨by omega,ru.2⟩
    · have := ih.2 i h; omega

end ProvableZdr.Llama2c.Qsort
