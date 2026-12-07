import LinuxUserProofs.Bridge.Call
import ProvableZdr.Spec.Gate.Trace

/-! Prefix observations for the wire proof, including events at the returning instruction. -/

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine X86.UserProcess LinuxUser LinuxUserProofs.Bridge
open ProvableZdr.Spec.Gate (Edge)

def Other (tid : Tid) (k : KernelState) (d : Decision) : Prop :=
  ∀ i, d = .run i → k.external.current ≠ some tid

/-- A list of the gate statement's actual edges, retaining events and intermediate states. -/
inductive Edges (tid : Tid) (Allow : KernelState → Decision → KernelState → Prop) :
    KernelState → List Edge → KernelState → Prop where
  | nil {k : KernelState} : Edges tid Allow k [] k
  | cons {k d u es tail v} :
      Engine.step Machine.Profile.platform k d = .next u es →
      (Other tid k d → Allow k d u) →
      Edges tid Allow u tail v → Edges tid Allow k (⟨k, d, u, es⟩ :: tail) v

/-- Both endpoint observations hold. Every owned turn is a completed user instruction with no
kernel events. The peer branch retains its admissibility and actual event list in the edge. -/
def AtEdge (tid : Tid) (Allow : KernelState → Decision → KernelState → Prop)
    (I : KernelState → Prop) (e : Edge) : Prop :=
  I e.before ∧ I e.after ∧
    ((∃ i, e.decision = .run i ∧ e.before.external.current = some tid ∧
        Ordinary tid e.before i e.after ∧ e.events = []) ∨
      (Other tid e.before e.decision ∧ Allow e.before e.decision e.after))

/-- A property of the actual before/after kernel states applies only on turns of this task. -/
def OnOwn (tid : Tid) (keeps : KernelState → StepInputs → KernelState → Prop) (e : Edge) : Prop :=
  ∀ i, e.decision = .run i → e.before.external.current = some tid → keeps e.before i e.after

def FramedEdge (tid : Tid) (Allow : KernelState → Decision → KernelState → Prop)
    (I : KernelState → Prop) (keeps : KernelState → StepInputs → KernelState → Prop) (e : Edge) : Prop :=
  AtEdge tid Allow I e ∧ OnOwn tid keeps e

/-- Every edge up to and including return preserves the caller's observation. If the trace
ends earlier we recover a live RAM suffix, so the next selected run cannot reject, gap, trap
or emit a kernel event. The suffix after the first certified return can run caller code. -/
theorem interval_with_frame [Bindings] {tid b Allow forms live done} {I : KernelState → Prop}
    (cert : Certificate tid b Allow forms live done)
    (liveI : ∀ {a s}, live a s → I s) (doneI : ∀ {a s}, done a s → I s)
    {keeps : KernelState → StepInputs → KernelState → Prop}
    (ownI : ∀ {a s i u}, live a s → Ordinary tid s i u → keeps s i u)
    {fuel r f k edges v} (ram : Path b fuel r f) (entry : live r k)
    (trace : Edges tid Allow k edges v) :
    ((∀ e ∈ edges, FramedEdge tid Allow I keeps e) ∧ ∃ a m, Path b m a f ∧ live a v) ∨
    ∃ pre post u, edges = pre ++ post ∧ Edges tid Allow k pre u ∧ done f u ∧
      (∀ e ∈ pre, FramedEdge tid Allow I keeps e) := by
  induction trace generalizing fuel r with
  | nil => exact .inl ⟨by simp, r, fuel, ram, entry⟩
  | @cons k d u es tail v step allow rest ih =>
    have extend {a m} (next : Path b m a f) (rel : live a u)
        (edge : FramedEdge tid Allow I keeps ⟨k, d, u, es⟩) :
        ((∀ e ∈ (⟨k, d, u, es⟩ : Edge) :: tail, FramedEdge tid Allow I keeps e) ∧
          ∃ a m, Path b m a f ∧ live a v) ∨
        ∃ pre post w, (⟨k, d, u, es⟩ : Edge) :: tail = pre ++ post ∧
          Edges tid Allow k pre w ∧ done f w ∧ (∀ e ∈ pre, FramedEdge tid Allow I keeps e) := by
      rcases ih next rel with ⟨good, suffixRun⟩ | ⟨pre, post, w, split, first, returned, good⟩
      · exact Or.inl ⟨by simpa [List.forall_mem_cons] using And.intro edge good, suffixRun⟩
      · exact Or.inr ⟨_ :: pre, post, w, by rw [split]; rfl, .cons step allow first, returned,
          by simpa [List.forall_mem_cons] using And.intro edge good⟩
    by_cases own : ∃ i, d = .run i ∧ k.external.current = some tid
    · obtain ⟨i, rfl, current⟩ := own
      have form := cert.covered entry current
      cases ram with
      | next first later =>
        obtain ⟨w, ordinary, rel⟩ := cert.advance entry current form first i
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
        exact extend later rel ⟨⟨liveI entry, liveI rel, .inl ⟨i, rfl, current, ordinary, rfl⟩⟩,
          fun _ h _ => by cases h; exact ownI entry ordinary⟩
      | last first =>
        obtain ⟨w, ordinary, final⟩ := cert.finish entry current form first i
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
        exact .inr ⟨[_], tail, u, rfl, .cons step allow .nil, final, by
          intro e he
          obtain rfl := List.mem_singleton.mp he
          exact ⟨⟨liveI entry, doneI final, .inl ⟨i, rfl, current, ordinary, rfl⟩⟩,
            fun _ h _ => by cases h; exact ownI entry ordinary⟩⟩
    · have other : Other tid k d := fun i hd hc => own ⟨i, hd, hc⟩
      have rel := cert.frame entry other step (allow other)
      exact extend ram rel ⟨⟨liveI entry, liveI rel, .inr ⟨other, allow other⟩⟩,
        fun i atRun current => (other i atRun current).elim⟩

/-- Project endpoint observations and ordinary user edges from the framed interval. -/
theorem interval [Bindings] {tid b Allow forms live done} {I : KernelState → Prop}
    (cert : Certificate tid b Allow forms live done)
    (liveI : ∀ {a s}, live a s → I s) (doneI : ∀ {a s}, done a s → I s)
    {fuel r f k edges v} (ram : Path b fuel r f) (entry : live r k)
    (trace : Edges tid Allow k edges v) :
    ((∀ e ∈ edges, AtEdge tid Allow I e) ∧ ∃ a m, Path b m a f ∧ live a v) ∨
    ∃ pre post u, edges = pre ++ post ∧ Edges tid Allow k pre u ∧ done f u ∧
      (∀ e ∈ pre, AtEdge tid Allow I e) := by
  rcases interval_with_frame cert liveI doneI (keeps := fun _ _ _ => True)
    (fun _ _ => True.intro) ram entry trace with ⟨checked, suffix⟩ | ⟨pre, post, u, eq, tr, result, checked⟩
  · exact .inl ⟨fun e mem => (checked e mem).1, suffix⟩
  · exact .inr ⟨pre, post, u, eq, tr, result, fun e mem => (checked e mem).1⟩

end ProvableZdr.Gate.CryptoBridge
