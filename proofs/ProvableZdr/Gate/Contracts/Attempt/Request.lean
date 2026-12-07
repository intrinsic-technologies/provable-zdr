import ProvableZdr.Gate.Contracts.Attempt.Monitor

/-! The monitor invariant across one request step and one file step of `observe`. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-! ### The request step -/

theorem fits_engine {p : Phase} {st : UInt32} {m : Option UInt8} {o : ByteArray} {q : Attempt}
    (h : q.waited.isSome = true ∧ q.drained = true ∧ q.marker.isSome = true ∧ (q.kill = some 0 ∨ q.kill = some (-3))) :
    InputFits p (.engine st m o) q := by
  cases p <;> first | exact h | trivial

theorem modify_active {a : Monitor} {f : Attempt → Attempt} {i : Nat} {q : Attempt}
    (act : a.active = some i) (found : a.attempts[i]? = some q) :
    (ModifyAttempt a f).active.bind ((ModifyAttempt a f).attempts[·]?) = some (f q) := by
  rw [modifyAttempt_active, act]
  simp [modifyAttempt_get, act, found]

theorem modify_active_eq {a : Monitor} {f : Attempt → Attempt} {i : Nat} {q q' : Attempt}
    (act : a.active = some i) (found : a.attempts[i]? = some q)
    (h : (ModifyAttempt a f).active.bind ((ModifyAttempt a f).attempts[·]?) = some q') : q' = f q := by
  rw [modify_active act found] at h
  exact (Option.some.inj h).symm

/-- Every field of `Mono` holds by unfolding the record update. -/
macro "mono_tac" : tactic => `(tactic| ((constructor <;> first
  | rfl | exact Nat.le_refl _ | exact fun h => h | exact fun _ => rfl | exact .inl rfl | exact fun h => .inl h
  | (simp only [Array.size_push]; omega) | (simp_all; done)); done))

theorem MInv.modify_at {a : Monitor} {f : Attempt → Attempt} {i : Nat} {q : Attempt} (h : MInv a)
    (act : a.active = some i) (found : a.attempts[i]? = some q)
    (good : Good q → PhaseOk a.session.phase q → Good (f q))
    (phase : PhaseOk a.session.phase q → PhaseOk a.session.phase (f q)) : MInv (ModifyAttempt a f) :=
  h.modify fun j q' act' found' g p => by
    rw [act] at act'; cases act'
    rw [found] at found'; cases found'
    exact ⟨good g p, phase p⟩

theorem MInv.mono_at {a : Monitor} {f : Attempt → Attempt} {i : Nat} {q : Attempt} (h : MInv a)
    (act : a.active = some i) (found : a.attempts[i]? = some q) (m : Mono q (f q)) : MInv (ModifyAttempt a f) :=
  h.modify_at act found (fun g _ => m.good g) m.phaseOk

theorem MInv.modifyWeak_at {a : Monitor} {f : Attempt → Attempt} {i : Nat} {q : Attempt} (h : MInv a)
    (act : a.active = some i) (found : a.attempts[i]? = some q)
    (good : Good q → PhaseOk a.session.phase q → Good (f q)) : Weak (ModifyAttempt a f) :=
  h.modifyWeak fun j q' act' found' g p => by
    rw [act] at act'; cases act'
    rw [found] at found'; cases found'
    exact good g p

theorem MInv.feed_modified {a : Monitor} {f : Attempt → Attempt} {i : Nat} {q : Attempt} {input : Input}
    (h : MInv (ModifyAttempt a f)) (act : a.active = some i) (found : a.attempts[i]? = some q)
    (fits : InputFits a.session.phase input (f q)) : MInv (Feed (ModifyAttempt a f) input) := by
  apply h.feed
  intro j q' act' found'
  rw [modifyAttempt_active, act] at act'
  cases act'
  rw [modifyAttempt_get] at found'
  simp only [act, ite_true, found, Option.map_some, Option.some.injEq] at found'
  subst found'
  rw [modifyAttempt_session]
  exact fits

theorem good_cleanup {q : Attempt} (g : Good q) (quiet : q.emittedReply = none) :
    Good {q with cleanupNeeded := true} :=
  ⟨fun e => by simp [quiet] at e, fun e => by simp [quiet] at e, g.2.2.1, fun _ => rfl, g.2.2.2.2⟩

theorem good_cleanupKill {q : Attempt} (g : Good q) (needed : q.cleanupNeeded = true) (n : Int) :
    Good {q with kill := some n, cleanupKilled := true} := by
  refine ⟨fun e c => ?_, g.2.1, g.2.2.1, fun _ => needed, g.2.2.2.2⟩
  have := (g.1 e c).1.2.2.1
  simp [needed] at this

/-- The fork return: the child is recorded and the fork result fed. -/
theorem MInv.fork_leaf {a : Monitor} {i : Nat} {q : Attempt} (h : MInv a) (act : a.active = some i)
    (found : a.attempts[i]? = some q) {k : Keys} {i' x y : Nat} (ph : a.session.phase = .forking k i' x y)
    (noChild : q.child = none) {f : Attempt → Attempt} {c : Option Tid} {pf b : Bool}
    (hf : ∀ x, f x = {x with child := c, parentFailed := pf}) (hb : b = c.isSome) (hpf : b = false → pf = true) :
    MInv (Feed (ModifyAttempt a f) (.forkResult b)) := by
  refine MInv.feed_modified (MInv.modify_at h act found ?_ ?_) act found ?_
  · intro g p
    rw [ph] at p
    simp only [PhaseOk] at p
    rw [hf]
    refine ⟨fun e => by simp [p.2.2] at e, fun e => by simp [p.2.2] at e, g.2.2.1, g.2.2.2.1, ?_⟩
    intro _
    exact g.2.2.2.2 noChild
  · intro p
    rw [ph] at p ⊢
    rw [hf]
    exact p
  · rw [ph, hf]
    cases b with
    | false => exact ⟨by simpa using hb.symm, hpf rfl⟩
    | true => exact hb.symm

/-- The clock sample before fork: the start time is recorded and fed. -/
theorem MInv.clock_leaf {a : Monitor} {i : Nat} {q : Attempt} (h : MInv a) (act : a.active = some i)
    (found : a.attempts[i]? = some q) {k : Keys} {i' : Nat} (ph : a.session.phase = .starting k i')
    {f : Attempt → Attempt} {t : Nat} (hf : ∀ x, f x = {x with t := some t, parentFailed := x.setupFailed})
    {input : Input} (fits : InputFits (.starting k i') input {q with t := some t, parentFailed := q.setupFailed}) :
    MInv (Feed (ModifyAttempt a f) input) := by
  refine MInv.feed_modified (MInv.modify_at h act found ?_ ?_) act found (by rw [ph, hf]; exact fits)
  · intro g p
    rw [ph] at p
    simp only [PhaseOk] at p
    rw [hf]
    exact ⟨fun e => by simp [p.2.2] at e, fun e => by simp [p.2.2] at e, g.2.2.1, g.2.2.2.1, g.2.2.2.2⟩
  · intro p
    rw [ph] at p ⊢
    rw [hf]
    exact p

/-- A terminal SIGKILL during cleanup, then the fatal input. -/
theorem MInv.cleanupKill_leaf {a c : Monitor} {i : Nat} {q : Attempt} (h : MInv a) (act : a.active = some i)
    (found : a.attempts[i]? = some q) {f : Attempt → Attempt} {n : Int}
    (hf : ∀ x, f x = {x with kill := some n, cleanupKilled := true}) (needed : q.cleanupNeeded = true)
    (ha : c.attempts = (ModifyAttempt a f).attempts) (hc : c.active = (ModifyAttempt a f).active) :
    MInv (Feed c .fatal) :=
  ((h.modifyWeak_at act found (fun g _ => by rw [hf]; exact good_cleanupKill g needed n)).congr ha hc).feed_fatal

set_option maxHeartbeats 2000000 in
theorem MInv.requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} (h : MInv a)
    {i : Nat} (act : a.active = some i) (found : a.attempts[i]? = some q) :
    MInv (RequestStep a q e c n) := by
  obtain ⟨q0, found0, phase⟩ := h.active i act
  rw [found] at found0
  cases found0
  have good := h.good i q found
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals try (exact h)
  all_goals try (exact h.congr rfl rfl rfl)
  all_goals try (exact h.feed_harmless trivial)
  all_goals try (refine MInv.mono_at h act found ?m; case m => mono_tac)
  all_goals try (refine (MInv.mono_at h act found ?m).feed_harmless trivial; case m => mono_tac)
  all_goals try (refine MInv.feed_modified (MInv.mono_at h act found ?m) act found ?f
                 case m => mono_tac
                 case f => rw [‹a.session.phase = _›]; rfl)
  all_goals try (refine MInv.feed_modified (MInv.mono_at h act found ?m) act found (fits_engine ?f)
                 case m => mono_tac
                 case f => (simp_all <;> omega))
  all_goals try (refine (MInv.modifyWeak_at h act found ?g).feed_fatal
                 case g =>
                   intro g p
                   rw [‹a.session.phase = _›] at p
                   simp only [PhaseOk] at p
                   exact good_cleanup g p.2.2.2)
  all_goals try (apply MInv.cleanupKill_leaf h act found <;> first | (intro x; rfl) | rfl | assumption; done)
  all_goals try (apply MInv.fork_leaf h act found <;>
                 first | (intro x; rfl) | assumption | (simp_all; done) | (intro; simp_all <;> omega)
                 done)
  all_goals try (apply MInv.clock_leaf h act found <;>
                 first | (intro x; rfl) | assumption | (simp only [InputFits, Pre]; simp_all; done)
                 done)

theorem MInv.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : MInv a) : MInv (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals try (exact h)
  all_goals try (exact h.congr rfl rfl rfl)
  all_goals try (exact h.feed_harmless trivial)
  all_goals try (exact MInv.feed_harmless (MInv.congr h rfl rfl rfl) trivial)

end ProvableZdr.Gate.Contracts.Attempt
