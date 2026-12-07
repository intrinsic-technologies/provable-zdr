import ProvableZdr.Llama2c.Musl.Fn.QsortRepairOrder

namespace ProvableZdr.Llama2c.Qsort
open SortTree

structure PrefixMove (a b : Keys) (n : Nat) : Prop where
  inside : ∀ i<n, ∃ j<n, b i=a j
  outside : ∀ i, n≤i → b i=a i

theorem PrefixMove.refl (a : Keys) (n : Nat) : PrefixMove a a n := ⟨fun i h => ⟨i,h,rfl⟩,fun _ _ => rfl⟩

theorem PrefixMove.grow {a b n k} (h : PrefixMove a b n) (le : n≤k) : PrefixMove a b k := by
  refine ⟨?_,fun i hi => h.outside i (by omega)⟩
  intro i hi; by_cases old : i<n
  · obtain ⟨j,hj,eq⟩ := h.inside i old; exact ⟨j,by omega,eq⟩
  · exact ⟨i,hi,h.outside i (by omega)⟩

theorem PrefixMove.then_ {a b c n} (h : PrefixMove a b n) (g : PrefixMove b c n) : PrefixMove a c n := by
  refine ⟨?_,fun i hi => (g.outside i hi).trans (h.outside i hi)⟩
  intro i hi; obtain ⟨j,hj,eq⟩ := g.inside i hi; obtain ⟨k,hk,old⟩ := h.inside j hj
  exact ⟨k,hk,eq.trans old⟩

structure RepairChange (a b : Keys) (u : Tree) (rest : List Tree) (trust : Bool) : Prop extends PrefixMove a b u.endIdx where
  order : ∀ {n m}, Forest n u rest m → Children a u → (trust=true → Heap a u) → RootOrder a rest → RootOrder b (u::rest)

theorem RepairOrder.change {a u rest trust p q} (r : RepairOrder a u rest trust p q) :
    RepairChange a ((a ∘ sourceIndex p) ∘ sourceIndex q) u rest trust :=
  ⟨⟨fun i hi => ⟨_,r.inside i hi,rfl⟩,fun i hi => congrArg a (r.outside i hi)⟩,r.ordered⟩

private theorem covers {n u rest mask} (f : Forest n u rest mask) {i} (lo : leftEdge u rest≤i) (hi : i<u.endIdx) :
    ∃ v∈u::rest, InTree v i := by
  induction f with
  | one => exact ⟨_,.head _,lo,hi⟩
  | @cons u prev rest mask f adj _ ih =>
    by_cases last : u.start≤i
    · exact ⟨_,.head _,last,hi⟩
    · obtain ⟨v,hv,inside⟩ := ih lo (by omega); exact ⟨v,.tail _ hv,inside⟩

theorem prefixMax {a u rest m} (shape : Shape u rest m) (order : RootOrder a (u::rest)) :
    ∀ i<u.endIdx, a i≤a u.root := by
  intro i hi
  obtain ⟨v,mem,inside⟩ := covers shape.forest (by rw [shape.origin]; omega) hi
  rcases List.mem_cons.mp mem with rfl|prev
  · exact order.parts.1.top inside
  · exact List.le_trans ((order.parts.2.1.heap prev).top inside) (order.parts.2.2 _ prev)

/-- Every position of the extracted suffix dominates all earlier positions.
For a suffix starting at zero this is bsearch's sortedness premise. -/
def Suffix (a : Keys) (n : Nat) := ∀ i j, i≤j → j<32000 → n≤j → a i≤a j

theorem Suffix.remove {a b u rest m k} (suffix : Suffix a u.endIdx) (shape : Shape u rest m)
    (order : RootOrder a (u::rest)) (pred : k+1=u.endIdx) (moves : PrefixMove a b k) : Suffix b k := by
  have root : k=u.root := by change k=u.endIdx-1; omega
  intro i j le bound high
  rw [moves.outside j high]
  have old (x) (hx : x≤j) : a x≤a j := by
    by_cases eq : j=k
    · subst j; rw [root]; exact prefixMax shape order x (by omega)
    · exact suffix x j hx bound (by omega)
  by_cases lt : i<k
  · obtain ⟨x,hx,eq⟩ := moves.inside i lt; rw [eq]; exact old x (by omega)
  · rw [moves.outside i (by omega)]; exact old i le

structure ExtractOrder (a : Keys) (u : Tree) (rest : List Tree) : Prop where
  forest : RootOrder a (u::rest)
  suffix : Suffix a u.endIdx

theorem splitOrder {a b c u rest m} (sh : Shape u rest m) (br : 2≤u.rank)
    (input : ExtractOrder a u rest) (left : RepairChange a b u.left rest true)
    (right : RepairChange b c u.right (u.left::rest) true) :
    ExtractOrder c u.right (u.left::rest) := by
  obtain ⟨lhs,rhs⟩ := split sh br
  obtain ⟨heap,older,_⟩ := input.forest.parts
  obtain ⟨l,r⟩ := heap.children br
  have after := left.order lhs.forest l.children (fun _ => l) older
  have adj := (u.partition br).2.1
  have rb := r.congr (fun i hi => left.outside i (by unfold InTree at hi; omega))
  have next := right.order rhs.forest rb.children (fun _ => rb) after
  have moves := (left.toPrefixMove.grow (Nat.le_trans (Nat.le_of_eq adj) (Nat.le_trans u.right.root_inside.1 (Nat.le_of_lt u.right.root_inside.2)))).then_ right.toPrefixMove
  have pred : u.right.endIdx+1=u.endIdx := by
    have e := (u.partition br).2.2.1; have := u.root_inside; unfold Tree.root at *; omega
  exact ⟨next,input.suffix.remove sh input.forest pred moves⟩

theorem singletonSorted {a u m} (sh : Shape u [] m) (leaf : u.rank≤1) (order : ExtractOrder a u []) :
    ∀ i j, i≤j → j<32000 → a i≤a j := by
  have end_ := (terminal sh leaf).2.2.1
  intro i j le hi
  by_cases zero : j=0
  · have eq : i=j := by omega
    rw [eq]; exact List.le_refl _
  · exact order.suffix i j le hi (by omega)

theorem dropOrder {a u prev rest m} (sh : Shape u (prev::rest) m) (order : ExtractOrder a u (prev::rest))
    (pred : prev.endIdx+1=u.endIdx) : ExtractOrder a prev rest :=
  ⟨order.forest.parts.2.1,order.suffix.remove sh order.forest pred (.refl _ _)⟩

end ProvableZdr.Llama2c.Qsort
