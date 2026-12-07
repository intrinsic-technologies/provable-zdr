import ProvableZdr.Llama2c.Calls.Room.Schedule

namespace ProvableZdr.Llama2c.Calls.Room

open LinuxUser Mallocng Budget

theorem writesProcess {m m' W} (h : KeptBytes m m' W) :
    m'.currentProcess? = m.currentProcess? := by
  obtain ⟨_, rfl⟩ := h.eq
  rfl

theorem storeProcess (m : KernelData) (b : BitVec 64) {n} (v : BitVec n) :
    (X86Proofs.memStore m b v).currentProcess? = m.currentProcess? :=
  writesProcess (KeptBytes.store m b v)

/-- The remaining sites fix the order. A return can only remove the head, and it
must supply the public charge for that site on the actual adjacent heaps. -/
inductive Prefix (first : HeapState) (plan : List Site) : HeapState → List Site → Prop where
  | start : Prefix first plan first plan
  | returned {I J rest} {s : Site} {r : BitVec 64} (prior : Prefix first plan I (s :: rest))
      (charge : CallCharge s.request r I J) : Prefix first plan J rest

theorem Site.growth {s : Site} {r H J} (paid : CallCharge s.request r H J) :
    J.dataPages ≤ H.dataPages + s.pages := by
  unfold Site.pages
  cases h : s.request with
  | none =>
    rw [h] at paid
    exact Nat.le_of_eq paid
  | some n =>
    rw [h] at paid
    exact paid.1

theorem Prefix.bounds {H I plan todo} (h : Prefix H plan I todo) :
    cost todo ≤ cost plan ∧ I.dataPages + cost todo ≤ H.dataPages + cost plan := by
  induction h with
  | start => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | returned prior charge ih =>
    have := Site.growth charge
    rw [cost_cons] at ih
    omega

/-- Reserve the suffix plus any caller-owned tail, including just after a null return. -/
theorem Prefix.remaining {m m' : KernelData} {H I plan todo tail}
    (h : Prefix H plan I todo) (entry : DataRoom m H (cost plan + tail))
    (process : m'.currentProcess? = m.currentProcess?) (base : I.dataBase = H.dataBase) :
    DataRoom m' I (cost todo + tail) := by
  obtain ⟨sub, pages⟩ := h.bounds
  apply residualRoom (cap := cost plan - cost todo) (m := m) (H := H) _ process base (by omega)
  rwa [show cost plan - cost todo + (cost todo + tail) = cost plan + tail by omega]

/-- The head's gross need at the physical call store. A free has zero need. -/
theorem Prefix.admits {m m' : KernelData} {H I plan rest s tail}
    (h : Prefix H plan I (s :: rest)) (entry : DataRoom m H (cost plan + tail))
    (process : m'.currentProcess? = m.currentProcess?) (base : I.dataBase = H.dataBase) :
    DataRoom m' I s.pages := by
  have pages := h.bounds.2
  rw [cost_cons] at pages
  exact prefixRoom entry process base (by omega)

/-- The room field in the public precondition, including its vacuous free case. -/
theorem Prefix.heapPreRoom {m m' : KernelData} {H I plan rest s tail}
    (h : Prefix H plan I (s :: rest)) (entry : DataRoom m H (cost plan + tail))
    (process : m'.currentProcess? = m.currentProcess?) (base : I.dataBase = H.dataBase) :
    ∀ n, s.request = some n → n ≤ 9223372036854771710 → DataRoom m' I (need n) := by
  intro n req _
  simpa only [Site.pages, req, Option.elim] using h.admits entry process base

/-- Project the new heap, result, process and base from the same public return.
Only the opening-to-physical-call process and base equalities are supplied by the caller. -/
theorem Prefix.afterPost {m : KernelData} {H plan rest s tail} {c : HeapCall} {o J depth}
    (prior : Prefix H plan c.H (s :: rest)) (entry : DataRoom m H (cost plan + tail))
    (process : c.call.mem.currentProcess? = m.currentProcess?) (base : c.H.dataBase = H.dataBase)
    (post : HeapPost c o J depth s.request) :
    Prefix H plan J rest ∧ DataRoom o.store J (cost rest + tail) := by
  have next := prior.returned post.charge
  exact ⟨next, next.remaining entry (post.frame.kernel.currentProcess.trans process)
    (post.dataBase.trans base)⟩

end ProvableZdr.Llama2c.Calls.Room
