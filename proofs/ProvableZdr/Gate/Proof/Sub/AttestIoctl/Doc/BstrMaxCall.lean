import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.LegCore
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrMaxCore
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.MemcpyLeg

/-! # A frame with one inner call

`field_with_call`: inside a frame interval, a field runs in two live phases around ONE nested
direct CALL. Phase 1 (`S1`) keeps the stack until an edge `C` pushes its own 5-byte frame. The
callee then runs with any stack effect; the first pop back to the base depth is crossed by
`cross` (given the CALL edge, the source invariant of the pop, the callee's segment `mid` as a
frame interval, and the call stack with the callee's frame on top, e.g. `cross_call` with the
callee's contract) into phase 2 (`S2`), which keeps the stack or pops (the RET). Either phase may
push into a dead mode `D` that never pops (e.g. `PanicDead`). Both invariants of each edge are
given to the step hypotheses, so a field may use `MachineControl` at the target state. At the end
of a frame interval with no open frame, every state is in phase 1, phase 2, or dead, and PID 1
was selected at the source of every edge (the crossing supplies the callee's edges).

`split_unique`: two splits `P0 ++ eC :: mid = pre' ++ eC :: body'` of one history at a CALL edge
`eC`, with `mid` and `body'` frame intervals with no open frame, are the same split. So the body
of a callee's contract (when it gives its frame interval) is the caller's segment. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- PID 1 selected at the source of every edge. -/
def AllSel (l : List Edge) : Prop := ∀ y ∈ l, Control.selected y.before

theorem AllSel.snoc {l : List Edge} {e : Edge} (all : AllSel l) (sel : Control.selected e.before) :
    AllSel (l ++ [e]) := by
  intro y mem
  rcases List.mem_append.mp mem with old | new
  · exact all y old
  · simp only [List.mem_singleton] at new
    subst new
    exact sel

section
variable (S1 S2 D : KernelState → Prop) (C : Edge → Prop)

/-- Phase 1 steps: keep, push the call's own frame (`C`), or push into the dead mode. -/
def CallLive1 : Prop :=
  ∀ {h w h' w'} {e : Edge}, Invariant installed h e.before w → Invariant installed h' e.after w' →
    S1 e.before → Engine.step P e.before e.decision = .next e.after e.events →
    (stackChange e = .keep ∧ S1 e.after) ∨ (stackChange e = .push ⟨e, 5⟩ ∧ C e) ∨
      ∃ g, stackChange e = .push g ∧ D e.after

/-- The pop back to the base depth after the call `eC` lands in phase 2, and PID 1 was selected
over the callee's segment `mid`. -/
def CallCross : Prop :=
  ∀ {Q mid : List Edge} {eC eR : Edge} {w w'}, C eC → S1 eC.before →
    Invariant installed (Q ++ eC :: mid) eR.before w →
    Invariant installed ((Q ++ eC :: mid) ++ [eR]) eR.after w' →
    callStack (Q ++ eC :: mid) = ⟨eC, 5⟩ :: callStack Q → FrameInterval mid [] →
    stackChange eR = .pop →
    Engine.step P eR.before eR.decision = .next eR.after eR.events → S2 eR.after ∧ AllSel mid

/-- Phase 2 steps: keep, pop (the RET), or push into the dead mode. -/
def CallLive2 : Prop :=
  ∀ {h w h' w'} {e : Edge}, Invariant installed h e.before w → Invariant installed h' e.after w' →
    S2 e.before → Engine.step P e.before e.decision = .next e.after e.events →
    (stackChange e = .keep ∧ S2 e.after) ∨ stackChange e = .pop ∨
      ∃ g, stackChange e = .push g ∧ D e.after

/-- The dead mode keeps or pushes and never pops (only a retire leaves it). -/
def CallDead : Prop :=
  ∀ {h w} {e : Edge}, Invariant installed h e.before w → D e.before →
    Engine.step P e.before e.decision = .next e.after e.events →
    ((stackChange e = .keep ∨ ∃ g, stackChange e = .push g) ∧ D e.after) ∨
      stackChange e = .retire

end

/-- The source of a pop edge has PID 1 selected (`pop_run`). -/
theorem pop_selected {e : Edge} (pop : stackChange e = .pop) : Control.selected e.before := by
  obtain ⟨s, d, u, es⟩ := e
  cases d
  case run i =>
    exact Classical.byContradiction fun no => by simp [stackChange, no] at pop
  all_goals simp [stackChange] at pop

private theorem field_with_call_gen {S1 S2 D : KernelState → Prop} {C : Edge → Prop}
    (sel1 : ∀ s, S1 s → Control.selected s) (sel2 : ∀ s, S2 s → Control.selected s)
    (selD : ∀ s, D s → Control.selected s)
    (live1 : CallLive1 S1 D C) (cross : CallCross S1 S2 C) (live2 : CallLive2 S2 D)
    (dead : CallDead D)
    {pre body : List Edge} {above : List CallFrame} {start s w}
    (initial : S1 start) (interval : FrameInterval body above)
    (path : DispatcherPath start body s) (inv : Invariant installed (pre ++ body) s w) :
    (above = [] ∧ (S1 s ∨ S2 s) ∧ AllSel body) ∨ (D s ∧ AllSel body) ∨
      ∃ X eC mid top, body = X ++ eC :: mid ∧ above = top ++ [⟨eC, 5⟩] ∧ C eC ∧ S1 eC.before ∧
        stackChange eC = .push ⟨eC, 5⟩ ∧ FrameInterval mid top ∧ AllSel (X ++ [eC]) := by
  induction interval generalizing s w with
  | start =>
    cases path
    exact .inl ⟨rfl, .inl initial, fun _ m => by cases m⟩
  | @keep body a e _ kept ih =>
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    rcases ih p1 prior with ⟨empty, old | old, all⟩ | ⟨old, all⟩ |
      ⟨X, eC, mid, top, eq, ab, c, s1, pushC, fi, all⟩
    · rcases live1 prior inv old run with ⟨_, next⟩ | ⟨push, _⟩ | ⟨g, push, _⟩
      · exact .inl ⟨empty, .inl next, all.snoc (sel1 _ old)⟩
      · rw [kept] at push; cases push
      · rw [kept] at push; cases push
    · rcases live2 prior inv old run with ⟨_, next⟩ | pop | ⟨g, push, _⟩
      · exact .inl ⟨empty, .inr next, all.snoc (sel2 _ old)⟩
      · rw [kept] at pop; cases pop
      · rw [kept] at push; cases push
    · rcases dead prior old run with ⟨_, next⟩ | ret
      · exact .inr (.inl ⟨next, all.snoc (selD _ old)⟩)
      · rw [kept] at ret; cases ret
    · exact .inr (.inr ⟨X, eC, mid ++ [e], top, by rw [eq]; simp, ab, c, s1, pushC,
        .keep fi kept, all⟩)
  | @push body a e g _ pushed ih =>
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    rcases ih p1 prior with ⟨empty, old | old, all⟩ | ⟨old, all⟩ |
      ⟨X, eC, mid, top, eq, ab, c, s1, pushC, fi, all⟩
    · rcases live1 prior inv old run with ⟨keep, _⟩ | ⟨push, call⟩ | ⟨g', _, next⟩
      · rw [pushed] at keep; cases keep
      · have push' := push
        rw [pushed] at push'
        cases push'
        subst empty
        exact .inr (.inr ⟨body, e, [], [], rfl, rfl, call, old, push, .start,
          all.snoc (sel1 _ old)⟩)
      · exact .inr (.inl ⟨next, all.snoc (sel1 _ old)⟩)
    · rcases live2 prior inv old run with ⟨keep, _⟩ | pop | ⟨g', _, next⟩
      · rw [pushed] at keep; cases keep
      · rw [pushed] at pop; cases pop
      · exact .inr (.inl ⟨next, all.snoc (sel2 _ old)⟩)
    · rcases dead prior old run with ⟨_, next⟩ | ret
      · exact .inr (.inl ⟨next, all.snoc (selD _ old)⟩)
      · rw [pushed] at ret; cases ret
    · exact .inr (.inr ⟨X, eC, mid ++ [e], g :: top, by rw [eq]; simp, by rw [ab]; rfl, c, s1,
        pushC, .push fi pushed, all⟩)
  | @pop body a e g _ popped ih =>
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    rcases ih p1 prior with ⟨empty, _⟩ | ⟨old, _⟩ |
      ⟨X, eC, mid, top, eq, ab, c, s1, pushC, fi, all⟩
    · cases empty
    · rcases dead prior old run with ⟨keep | ⟨g', push⟩, _⟩ | ret
      · rw [popped] at keep; cases keep
      · rw [popped] at push; cases push
      · rw [popped] at ret; cases ret
    · cases top with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at ab
        obtain ⟨rfl, rfl⟩ := ab
        have stack : callStack ((pre ++ X) ++ eC :: mid) = ⟨eC, 5⟩ :: callStack (pre ++ X) := by
          rw [show (pre ++ X) ++ eC :: mid = ((pre ++ X) ++ [eC]) ++ mid by simp,
            callStack_of_interval fi, callStack_snoc, pushC]
          rfl
        have before : Invariant installed ((pre ++ X) ++ eC :: mid) e.before v := by
          simpa [eq, List.append_assoc] using prior
        have after : Invariant installed (((pre ++ X) ++ eC :: mid) ++ [e]) e.after w := by
          simpa [eq, List.append_assoc] using inv
        obtain ⟨two, quiet⟩ := cross c s1 before after stack fi popped run
        have selR : Control.selected e.before := pop_selected popped
        refine .inl ⟨rfl, .inr two, ?_⟩
        rw [eq]
        intro y mem
        rcases List.mem_append.mp mem with inBody | inLast
        · rcases List.mem_append.mp inBody with inX | inCM
          · exact all y (List.mem_append_left _ inX)
          · rcases List.mem_cons.mp inCM with rfl | inMid
            · exact all y (List.mem_append_right _ (List.mem_singleton_self _))
            · exact quiet y inMid
        · rw [List.mem_singleton.mp inLast]; exact selR
      | cons t top' =>
        simp only [List.cons_append, List.cons.injEq] at ab
        obtain ⟨rfl, rfl⟩ := ab
        exact .inr (.inr ⟨X, eC, mid ++ [e], top', by rw [eq]; simp, rfl, c, s1, pushC,
          .pop fi popped, all⟩)

/-- **A frame with one inner call.** At the end of a frame interval with no open frame, the
state is in phase 1, phase 2, or the dead mode, and PID 1 was selected at every edge's source. -/
theorem field_with_call {S1 S2 D : KernelState → Prop} {C : Edge → Prop}
    (sel1 : ∀ s, S1 s → Control.selected s) (sel2 : ∀ s, S2 s → Control.selected s)
    (selD : ∀ s, D s → Control.selected s)
    (live1 : CallLive1 S1 D C) (cross : CallCross S1 S2 C) (live2 : CallLive2 S2 D)
    (dead : CallDead D)
    {pre body : List Edge} {start s w}
    (initial : S1 start) (interval : FrameInterval body [])
    (path : DispatcherPath start body s) (inv : Invariant installed (pre ++ body) s w) :
    (S1 s ∨ S2 s ∨ D s) ∧ AllSel body := by
  rcases field_with_call_gen sel1 sel2 selD live1 cross live2 dead initial interval path inv with
    ⟨_, one | two, all⟩ | ⟨gone, all⟩ | ⟨_, _, _, top, _, ab, _⟩
  · exact ⟨.inl one, all⟩
  · exact ⟨.inr (.inl two), all⟩
  · exact ⟨.inr (.inr gone), all⟩
  · cases top <;> simp at ab

/-! ### The callee's body is the caller's segment -/

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
