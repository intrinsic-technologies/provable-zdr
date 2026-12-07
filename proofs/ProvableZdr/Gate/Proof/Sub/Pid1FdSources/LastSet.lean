import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Sub.Kept.Edge

/-! # The edge that set PID 1's visible context

`LastSet h s`: PID 1's visible context at `s` (running or parked, `Control.scrubContext`) has
not moved since the edge `x` that produced it. After `x` no edge is an instruction of PID 1 and
PID 1 shows that same context at the source of every later edge. `x` is PID 1's own instruction
or an edge that did not start from that context; by `Census.NonPid1Frame` the latter completes a
call PID 1 carried at its source. With no such edge the context is the boot context.

It is a carried fact (`SourceFacts.carried`): its step reads only the source `MachineInv`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine

/-- The edge is an instruction of PID 1: a run decision while PID 1 is selected. -/
def OwnRun (e : Edge) : Prop := ∃ i, e.decision = .run i ∧ Control.selected e.before

/-- PID 1 shows `ctx` at the source of every edge of `post`, none of which is its instruction. -/
def Unmoved (ctx : ThreadContext) (post : List Edge) : Prop :=
  ∀ y ∈ post, Control.scrubContext y.before = some ctx ∧ ¬ OwnRun y

/-- The edge that set PID 1's visible context. -/
def LastSet (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx →
    Unmoved ctx h ∨
    ∃ pre x post, h = pre ++ x :: post ∧ Control.scrubContext x.after = some ctx ∧
      (OwnRun x ∨ Control.scrubContext x.before ≠ some ctx) ∧ Unmoved ctx post

theorem Unmoved.snoc {ctx : ThreadContext} {post : List Edge} {e : Edge} (old : Unmoved ctx post)
    (shown : Control.scrubContext e.before = some ctx) (notOwn : ¬ OwnRun e) :
    Unmoved ctx (post ++ [e]) := by
  intro y mem
  rcases List.mem_append.mp mem with inPost | last
  · exact old y inPost
  · cases List.mem_singleton.mp last
    exact ⟨shown, notOwn⟩

theorem LastSet.boot {s : KernelState} : LastSet [] s :=
  fun _ _ => .inl (fun _ mem => (List.not_mem_nil mem).elim)

theorem LastSet.step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : LastSet h s) (step : Engine.step P s d = .next u es) :
    LastSet (h ++ [⟨s, d, u, es⟩]) u := by
  intro ctx shown
  by_cases own : OwnRun ⟨s, d, u, es⟩
  · exact .inr ⟨h, ⟨s, d, u, es⟩, [], rfl, shown, .inl own, fun _ mem => (List.not_mem_nil mem).elim⟩
  · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i di sel => own ⟨i, di, sel⟩
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
    rcases frame.visible ctx shown with prev | ⟨t, entry, v, found, carries, rfl⟩
    · rcases old _ prev with since | ⟨pre, x, post, split, set, how, unmoved⟩
      · exact .inl (since.snoc prev own)
      · exact .inr ⟨pre, x, post ++ [⟨s, d, u, es⟩], by rw [split]; simp, set, how,
          unmoved.snoc prev own⟩
    · refine .inr ⟨h, ⟨s, d, u, es⟩, [], rfl, shown, .inr ?_,
        fun _ mem => (List.not_mem_nil mem).elim⟩
      intro was
      exact Sub.Kept.not_carries_of_shown was found carries

/-- `LastSet` at every source of the history induction. -/
theorem lastSet {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : LastSet h s :=
  SourceFacts.carried (X := LastSet) (fun _ _ => LastSet.boot)
    (fun inv src old step => LastSet.step inv src.machine old step) inv src

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
