import ProvableZdr.Gate.Contracts.Receive.LoadMonitor

/-! # The session's actions from a ready phase

Session-level facts, with no monitor and no machine state.

* A step only appends to the session's actions (`step_actions`).
* A stopped session stays stopped (`step_terminal`).
* From a `.ready` session with actions `A`, the session has either dispatched nothing (still
  `.ready` with actions `A`), or stopped, or its first action after `A` is not the
  `closeRequestFds` of a stop (`Track`, `track_fold`). So a session that was `.starting` at some
  point after `A` never ends with exactly a stop's two actions after `A`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def drain_def reading_def emit_def pause_def
  sendFrame_def noChild_def sealBeforeSleep_def)
open ProvableZdr.Gate.Proof.Receive (rejectLoad_def dispatch_def)

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-! ### Actions only grow -/

theorem advance_actions (s : Session) (input : Input) :
    s.actions.toList <+: (Advance s input).actions.toList := by
  rw [advance_def]
  split <;> (try simp only [noChild_def, sealBeforeSleep_def, sendFrame_def, emit_def, pause_def,
    rejectLoad_def]) <;> (repeat' split) <;>
    simp [List.prefix_append, List.append_assoc]

theorem dispatch_actions (s : Session) (f : Frame) :
    s.actions.toList <+: (Dispatch s f).actions.toList := by
  rw [dispatch_def]
  split <;> (try simp only [sendFrame_def, emit_def, pause_def, rejectLoad_def]) <;>
    (repeat' split) <;> simp [List.prefix_append, List.append_assoc]

theorem dispatch_actions' (s : Session) (bytes : ByteArray) (f : Frame) :
    s.actions.toList <+: (Dispatch {s with pending := bytes} f).actions.toList :=
  dispatch_actions {s with pending := bytes} f

theorem drain_actions : ∀ (fuel : Nat) (s : Session),
    s.actions.toList <+: (Drain fuel s).actions.toList
  | 0, s => by rw [drain_def]; exact List.prefix_rfl
  | fuel+1, s => by
    rw [drain_def]
    simp only [Id.run, pure]
    repeat' split
    · exact List.prefix_rfl
    · rw [pause_def]; simp [List.prefix_append]
    · exact List.prefix_rfl
    · exact (dispatch_actions' s _ _).trans (drain_actions fuel _)

/-- A step only appends to the session's actions. -/
theorem step_actions (s : Session) (input : Input) :
    s.actions.toList <+: (step s input).actions.toList := by
  unfold step
  exact (advance_actions s input).trans (drain_actions _ _)

theorem fold_actions : ∀ (ins : List Input) (s : Session),
    s.actions.toList <+: (ins.foldl step s).actions.toList
  | [], _ => List.prefix_rfl
  | i :: ins, s => (step_actions s i).trans (fold_actions ins (step s i))

/-! ### A stopped session stays stopped -/

/-- The phases of a stopped session. -/
def Terminal : Phase → Prop
  | .truncating | .retryTruncate | .paused => True
  | _ => False

theorem drain_idle (fuel : Nat) (s : Session) (idle : Reading s.phase = false) :
    Drain fuel s = s := by
  cases fuel <;> rw [drain_def]
  simp [idle]

theorem terminal_idle {p : Phase} (t : Terminal p) : Reading p = false := by
  cases p <;> first | exact t.elim | (rw [reading_def])

theorem advance_terminal {s : Session} (input : Input) (t : Terminal s.phase) :
    Terminal (Advance s input).phase := by
  obtain ⟨life, p, bytes, acts⟩ := s
  cases p <;> first | exact t.elim | skip
  all_goals
    cases input <;> first
      | exact True.intro
      | (rename_i r; cases r <;> exact True.intro)

theorem step_terminal {s : Session} (input : Input) (t : Terminal s.phase) :
    Terminal (step s input).phase := by
  have next := advance_terminal input t
  unfold step
  rw [drain_idle _ _ (terminal_idle next)]
  exact next

/-! ### From a ready phase -/

/-- From a `.ready keys index` session with actions `A`: nothing dispatched yet, or stopped, or
the first action after `A` is not the `closeRequestFds` of a stop. -/
def Track (A : Array Action) (keys : Keys) (index : Nat) (s : Session) : Prop :=
  (s.phase = .ready keys index ∧ s.actions = A) ∨ Terminal s.phase ∨
    ∃ a more, s.actions.toList = A.toList ++ a :: more ∧ a ≠ .closeRequestFds

/-- A record dispatched in the ready phase stops the session or emits a first action that is not
a stop's; either way the session no longer reads. -/
theorem dispatch_ready {s : Session} {keys index} (phase : s.phase = .ready keys index)
    (f : Frame) :
    Reading (Dispatch s f).phase = false ∧ (Terminal (Dispatch s f).phase ∨
      ∃ a more, (Dispatch s f).actions.toList = s.actions.toList ++ a :: more ∧
        a ≠ .closeRequestFds) := by
  obtain ⟨life, p, bytes, acts⟩ := s
  cases phase
  rw [dispatch_def]
  split <;> (try simp only [sendFrame_def, emit_def, pause_def, rejectLoad_def]) <;>
    (repeat' split) <;> first
      | (simp_all; done)
      | exact ⟨by rw [reading_def], .inl trivial⟩
      | (refine ⟨by rw [reading_def], .inr ⟨?_, ?_, ?_, ?_⟩⟩
         rotate_left 2
         · simp only [Array.toList_push, List.append_assoc]; rfl
         · intro h; cases h)

theorem drain_dispatch_ready (fuel : Nat) {s : Session} {keys index}
    (phase : s.phase = .ready keys index) (bytes : ByteArray) (f : Frame) :
    Terminal (Drain fuel (Dispatch {s with pending := bytes} f)).phase ∨
      ∃ a more, (Drain fuel (Dispatch {s with pending := bytes} f)).actions.toList =
        s.actions.toList ++ a :: more ∧ a ≠ .closeRequestFds := by
  obtain ⟨idle, out⟩ := dispatch_ready (s := {s with pending := bytes}) phase f
  rw [drain_idle _ _ idle]
  exact out

theorem drain_ready : ∀ (fuel : Nat) {s : Session} {keys index},
    s.phase = .ready keys index →
    ((Drain fuel s).phase = .ready keys index ∧ (Drain fuel s).actions = s.actions) ∨
      Terminal (Drain fuel s).phase ∨
      ∃ a more, (Drain fuel s).actions.toList = s.actions.toList ++ a :: more ∧
        a ≠ .closeRequestFds
  | 0, s, _, _, phase => by rw [drain_def]; exact .inl ⟨phase, rfl⟩
  | fuel+1, s, keys, index, phase => by
    rw [drain_def]
    simp only [Id.run, pure]
    repeat' split
    · exact .inl ⟨phase, rfl⟩
    · rw [pause_def]; exact .inr (.inl trivial)
    · exact .inl ⟨phase, rfl⟩
    · exact .inr (drain_dispatch_ready fuel phase _ _)

theorem advance_ready {s : Session} {keys index} (phase : s.phase = .ready keys index)
    (input : Input) :
    ((Advance s input).phase = .ready keys index ∧ (Advance s input).actions = s.actions) ∨
      Advance s input = (privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause) s := by
  obtain ⟨life, p, bytes, acts⟩ := s
  cases phase
  cases input <;> first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr rfl

/-- One step of a ready session. -/
theorem step_ready {s : Session} {keys index} (phase : s.phase = .ready keys index)
    (input : Input) : Track s.actions keys index (step s input) := by
  unfold step
  rcases advance_ready phase input with ⟨ph, acts⟩ | stop
  · rcases drain_ready _ ph with ⟨same, keep⟩ | t | ⟨a, more, eq, ne⟩
    · exact .inl ⟨same, keep.trans acts⟩
    · exact .inr (.inl t)
    · exact .inr (.inr ⟨a, more, by rw [eq, acts], ne⟩)
  · rw [stop, drain_idle _ _ (by rw [pause_def, reading_def])]
    rw [pause_def]
    exact .inr (.inl trivial)

theorem track_step {A : Array Action} {keys index} {s : Session} (track : Track A keys index s)
    (input : Input) : Track A keys index (step s input) := by
  rcases track with ⟨phase, acts⟩ | t | ⟨a, more, eq, ne⟩
  · subst acts
    exact step_ready phase input
  · exact .inr (.inl (step_terminal input t))
  · obtain ⟨tail, grown⟩ := step_actions s input
    exact .inr (.inr ⟨a, more ++ tail, by rw [← grown, eq, List.append_assoc]; rfl, ne⟩)

theorem track_fold {A : Array Action} {keys index} : ∀ (ins : List Input) {s : Session},
    Track A keys index s → Track A keys index (ins.foldl step s)
  | [], _, track => track
  | i :: ins, _, track => track_fold ins (track_step track i)

/-- A session that was starting an attempt at some point after a ready phase with actions `A`
has, from then on, a first action after `A` that is not a stop's. -/
theorem track_started {A : Array Action} {keys index} {s : Session} {keys' i'}
    (track : Track A keys index s) (started : s.phase = .starting keys' i') (rest : List Input) :
    ∃ a more, (rest.foldl step s).actions.toList = A.toList ++ a :: more ∧
      a ≠ .closeRequestFds := by
  rcases track with ⟨phase, _⟩ | t | ⟨a, more, eq, ne⟩
  · rw [started] at phase; cases phase
  · rw [started] at t; exact t.elim
  · obtain ⟨tail, grown⟩ := fold_actions rest s
    exact ⟨a, more ++ tail, by rw [← grown, eq, List.append_assoc]; rfl, ne⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
