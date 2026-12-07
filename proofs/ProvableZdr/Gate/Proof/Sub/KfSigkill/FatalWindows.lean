import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalLoader

/-! # `FatalOnlyKills` from a per-edge status catalog

The three outcome windows of `FatalOnlyKills`, from single-edge facts about the child `tid`:

* `Good L tid k`: every exit status recorded for the child (its group's committed exit, its leader
  status, its task's exit work) is SIGKILL, a voluntary exit, or, once a loader death happened
  (`L`), the loader's SIGSEGV; only SIGKILL is queued for it; and a leader status is recorded only
  once the child's task is gone.
* `StatusStep`: one edge from a held source keeps `Good`, with the loader death of that edge added;
  an exit event of the child reports a good status and publishes it; a published status stays while
  the group exists; no group appears; an exiting child stays exiting; a loader death leaves the child
  exiting and is no exec; no task of the child appears.
* `ForkFresh`: the child starts with nothing recorded and nothing queued.
* `ReporterFinal`: after the reporter's failed marker write the child neither execs nor dies in the
  loader.

Walking the suffix from the fork (`good_walk`), an exit of the child by a signal other than SIGKILL
is the loader's SIGSEGV after a loader death on the suffix (`exit_loader`). With no outcome on the
suffix that is `LoaderDeathFor` (`loaderDeathFor_of_edge`). In the other two windows it cannot
happen: after a loader death the child makes no outcome (`quiet_after_loader`), a loader death is
no outcome, and after a failed reporter write there is no loader death. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

/-- The child's recorded exit statuses are good for `L`, and only SIGKILL is queued for it. -/
structure Good (L : ExitConditions) (tid : Tid) (k : KernelData) : Prop where
  group : ∀ p st, k.process? tid.toProcessId = some p → p.groupExit = some st → ConditionalStatus L st
  leader : ∀ p st, k.process? tid.toProcessId = some p → p.leaderExitStatus = some st →
    ConditionalStatus L st
  work : ∀ t w, k.task? tid = some t → t.exitWork = some w → ConditionalStatus L w.status
  pending : ∀ t, k.task? tid = some t → ∀ i ∈ t.pendingSignals, i.number = Signal.SIGKILL
  shared : ∀ p, k.process? tid.toProcessId = some p → ∀ i ∈ p.sharedPending,
    i.number = Signal.SIGKILL
  /-- A leader status is recorded only once the child's task is gone (`finishProcess`). -/
  zombie : ∀ p st, k.process? tid.toProcessId = some p → p.leaderExitStatus = some st →
    k.task? tid = none

theorem Good.mono {a b voluntary : Prop} {tid : Tid} {k : KernelData} (imp : a → b) (g : Good ⟨a, voluntary⟩ tid k) :
    Good ⟨b, voluntary⟩ tid k :=
  ⟨fun p st f e => (g.group p st f e).mono imp, fun p st f e => (g.leader p st f e).mono imp,
    fun t w f e => (g.work t w f e).mono imp, g.pending, g.shared, g.zombie⟩

/-- The child's `execve` dies in the loader on this reply edge (the `loader` premise of
`loaderDeathFor_of_edge`). -/
def LoaderEdge (tid : Tid) (e : Edge) : Prop :=
  ∃ answers, ∃ (pend : KernelData.PendingSyscall e.before.external tid), ∃ file,
    e.decision = .reply answers ∧ e.before.external.pendingSyscall? tid = some pend ∧
    Engine.syscallNumber pend.entry.context = 59 ∧ Event.execLoaderDeath tid.toProcessId file ∈ e.events

/-- The child's task, if any, is exiting. -/
def ChildInExitPhase (k : KernelData) (tid : Tid) : Prop :=
  ∀ t, k.task? tid = some t → ∃ w, t.phase = .exiting w

/-- One edge of the child's attempt, for the child's statuses. -/
structure StatusEdge (L : Prop) (tid : Tid) (e : Edge) (voluntary : Prop := True) : Prop where
  good : Good ⟨L ∨ LoaderEdge tid e, voluntary⟩ tid e.after.external
  /-- An exit of the child reports a good status, published unless the group was reaped on the
  same edge (PID 1 may ignore `SIGCHLD`); the child and its group were present before. -/
  exits : ∀ st, Event.exit tid.toProcessId st ∈ e.events →
    ConditionalStatus ⟨L ∨ LoaderEdge tid e, voluntary⟩ st ∧
      ((e.after.external.process? tid.toProcessId).isSome = true →
        (e.after.external.process? tid.toProcessId).bind Process.exitStatus = some st) ∧
      (e.before.external.task? tid).isSome = true ∧
      (e.before.external.process? tid.toProcessId).isSome = true
  published : ∀ st, (e.before.external.process? tid.toProcessId).bind Process.exitStatus = some st →
    (e.after.external.process? tid.toProcessId).isSome = true →
    (e.after.external.process? tid.toProcessId).bind Process.exitStatus = some st
  group : (e.after.external.process? tid.toProcessId).isSome = true →
    (e.before.external.process? tid.toProcessId).isSome = true
  exiting : ChildInExitPhase e.before.external tid → ChildInExitPhase e.after.external tid
  loader : LoaderEdge tid e → ChildInExitPhase e.after.external tid ∧ executed e tid = false
  task : (e.after.external.task? tid).isSome = true → (e.before.external.task? tid).isSome = true

/-- The per-edge status catalog: an edge from a held source, with no successful PID-1 fork, on
which a resumable child is not the engine. -/
def StatusStep : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
    {es : List Event} {tid : Tid} {L : Prop}, Invariant installed h s w → SourceFacts h s →
    tid ≠ pid1 → ((Extra.taskResume? s tid).isSome = true → childExecutable s tid ≠ some 4) →
    ProcessDomain s.external (some tid) → Engine.step P s d = .next u es →
    (∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n →
      False) →
    Good L tid s.external → StatusEdge L tid ⟨s, d, u, es⟩

/-- `AtFork` with the source facts of the history. -/
def AtForkSrc (P : List Edge → Attempt → Tid → PipeId → List Edge → Edge → List Edge → Prop) :
    Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call},
    Invariant installed h s w → SourceFacts h s → (monAt installed h).attempts[idx]? = some q →
    q.emittedReply.isSome = true → q.child = some tid → q.pipes[2]? = some status →
    attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix → fork.call = some c → c.tid = pid1 →
    c.nr = 57 → c.result = some (Int.ofNat tid.val) → P h q tid status prior fork suffix

/-- The forked child starts with nothing recorded and nothing queued. -/
def ForkFresh : Prop := AtForkSrc fun _ _ tid _ _ fork _ => Good False tid fork.after.external

/-- After the reporter's failed marker write, the child neither execs nor dies in the loader. -/
def ReporterFinal : Prop :=
  AtForkSrc fun _ _ tid status _ _ suffix => ∀ (i j : Nat) (x y : Edge), suffix[i]? = some x →
    preExecObservation tid status x = some .reporterBlocked → i < j → suffix[j]? = some y →
    executed y tid = false ∧ ¬ LoaderEdge tid y

/-- A loader death among the first `k` suffix edges. -/
def LoaderBefore (tid : Tid) (suffix : List Edge) (k : Nat) : Prop :=
  ∃ j < k, ∃ y, suffix[j]? = some y ∧ LoaderEdge tid y

/-! ## Outcomes of an exiting child -/

theorem no_pending_of_exiting {k : KernelData} {tid : Tid} (ex : ChildInExitPhase k tid) :
    k.pendingSyscall? tid = none := by
  cases hp : k.pendingSyscall? tid with
  | none => rfl
  | some ref =>
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup ref
    obtain ⟨w, ph⟩ := ex _ found
    rw [ph] at phase
    cases phase

theorem not_executed_of_exiting {tid : Tid} {y : Edge} (ex : ChildInExitPhase y.before.external tid) :
    executed y tid = false := by
  have noPend := no_pending_of_exiting ex
  obtain ⟨before, d, after, events⟩ := y
  cases d with
  | reply a =>
    simp only [executed, Id.run]
    split
    · rfl
    · cases ht : before.external.task? tid with
      | none => simp <;> rfl
      | some t =>
        obtain ⟨w, ph⟩ := ex t ht
        simp [ph, noPend] <;> rfl
  | _ => simp [executed, Id.run] <;> rfl

theorem no_call_of_exiting {tid : Tid} {y : Edge} (ex : ChildInExitPhase y.before.external tid) :
    ∀ c, y.call = some c → c.tid ≠ tid := by
  intro c call same
  cases d : y.decision with
  | reply a =>
    obtain ⟨ref, pend, _⟩ := call_reply d call
    have none_ := no_pending_of_exiting ex
    rw [← same] at none_
    rw [none_] at pend
    cases pend
  | resume t a =>
    obtain ⟨who, task, entry, wt, found, blocked, _⟩ := call_resume d call
    rw [← who, same] at found
    obtain ⟨w, ph⟩ := ex task found
    rw [ph] at blocked
    cases blocked
  | _ => simp [Edge.call, d] at call

/-- An exiting child makes no pre-exec outcome. -/
theorem quiet_of_exiting {tid : Tid} {status : PipeId} {y : Edge}
    (ex : ChildInExitPhase y.before.external tid) : preExecObservation tid status y = none := by
  have noExec := not_executed_of_exiting ex
  have noCall := no_call_of_exiting ex
  unfold preExecObservation
  simp only [noExec, Bool.false_eq_true, ↓reduceIte]
  cases hc : y.call with
  | none => rfl
  | some c =>
    have ne := noCall c hc
    simp [ne, guard]

/-- A loader death is no outcome: it is no exec, and its call is `execve`. -/
theorem quiet_of_loader {tid : Tid} {status : PipeId} {y : Edge} (loader : LoaderEdge tid y)
    (noExec : executed y tid = false) : preExecObservation tid status y = none := by
  obtain ⟨answers, pend, file, d, found, number, _⟩ := loader
  unfold preExecObservation
  simp only [noExec, Bool.false_eq_true, ↓reduceIte]
  cases hc : y.call with
  | none => rfl
  | some c =>
    obtain ⟨ref, pend', nr, _⟩ := call_reply d hc
    by_cases who : c.tid = tid
    · have eq : ref.entry = pend.entry := by
        subst who
        rw [found] at pend'
        cases pend'
        rfl
      have : c.nr = 59 := by rw [nr, eq, number]; rfl
      simp [who, this, guard]
    · simp [who, guard]

/-! ## The walk over the suffix -/

/-- An edge keeps the outstanding child, clears it, or is a PID-1 fork with a result. -/
theorem childAfter_cases (o : Option Tid) (y : Edge) :
    childAfter o y = o ∨ childAfter o y = none ∨
      ∃ c n, y.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some n := by
  unfold childAfter
  cases hc : y.call with
  | none => exact .inl rfl
  | some c =>
    simp only
    by_cases who : c.tid = pid1
    · simp only [who, ne_eq, not_true_eq_false, ↓reduceIte]
      split
      next n h1 h2 => exact .inr (.inr ⟨c, n, rfl, who, h1, h2⟩)
      next n _ _ =>
        split
        · split
          · exact .inr (.inl rfl)
          · exact .inl rfl
        · exact .inr (.inl rfl)
      next => exact .inl rfl
    · simp [who]

/-- Before a later fork, the outstanding child stays `tid` or none. -/
theorem outstanding_fold {tid : Tid} (ys : List Edge) {o : Option Tid}
    (start : o = some tid ∨ o = none)
    (noFork : ∀ y ∈ ys, ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) :
    ys.foldl childAfter o = some tid ∨ ys.foldl childAfter o = none := by
  induction ys generalizing o with
  | nil => exact start
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih _ (fun z mem => noFork z (List.mem_cons_of_mem _ mem))
    rcases childAfter_cases o y with same | gone | ⟨c, n, hc, who, nr, res⟩
    · rw [same]; exact start
    · exact .inr gone
    · exact (noFork y List.mem_cons_self c n hc who nr res).elim

/-- The process domain at a suffix edge is PID 1 and the child. -/
theorem domain_at {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt}
    {tid : Tid} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    {k : Nat} {e : Edge} (atK : suffix[k]? = some e) :
    ProcessDomain e.before.external (some tid) := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨_, _, _, laterFork, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq index
    split call who nr result (by omega)
  obtain ⟨base, rest, hist, _, _, empty⟩ := site inv index split call who nr result (by omega)
  obtain ⟨⟨v, invX⟩, _, _⟩ := facts_at inv src (split_at hist atK)
  have dom := invX.endpoint.refined.lifetime.domain
  have atFork : outstandingChild ((base ++ prior) ++ [fork]) = some tid := by
    rw [outstandingChild_snoc, empty]
    have pos : (0 : Int) < Int.ofNat tid.val := by simp; omega
    simp [childAfter, call, who, nr, result]
    omega
  have kept : outstandingChild ((base ++ prior) ++ fork :: suffix.take k) = some tid ∨
      outstandingChild ((base ++ prior) ++ fork :: suffix.take k) = none := by
    have eq : (base ++ prior) ++ fork :: suffix.take k = ((base ++ prior) ++ [fork]) ++ suffix.take k := by
      simp
    rw [eq, outstandingChild, List.foldl_append]
    exact outstanding_fold _ (.inl atFork)
      (fun y mem => laterFork y (List.mem_of_mem_take mem))
  rcases kept with same | gone
  · rw [same] at dom; exact dom
  · rw [gone] at dom
    refine ⟨fun t mem => ?_, fun pid mem => ?_⟩
    · rcases dom.task t mem with p | n
      · exact .inl p
      · cases n
    · rcases dom.group pid mem with p | n
      · exact .inl p
      · cases n

/-- The facts at a suffix edge: its source carries the invariant and the source facts, it is a
step, it is no successful PID-1 fork, and it sits between consecutive cuts of the suffix. -/
theorem edge_facts {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt}
    {tid : Tid} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    {k : Nat} {e : Edge} (atK : suffix[k]? = some e) :
    (∃ pre v, Invariant installed pre e.before v ∧ SourceFacts pre e.before) ∧
    Engine.step P e.before e.decision = .next e.after e.events ∧
    (∀ c' n, e.call = some c' → c'.tid = pid1 → c'.nr = 57 → c'.result = some n → False) ∧
    MarkerHistory.stateAt fork.after suffix k = e.before ∧
    MarkerHistory.stateAt fork.after suffix (k + 1) = e.after := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨_, _, _, laterFork, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq index
    split call who nr result (by omega)
  obtain ⟨base, rest, hist, _, _, _⟩ := site inv index split call who nr result (by omega)
  obtain ⟨⟨v, invX⟩, srcX, step⟩ := facts_at inv src (split_at hist atK)
  have reach : Reached installed ((base ++ prior) ++ fork :: (suffix ++ rest)) s := hist ▸ inv.reached
  have path := (CallSetup.last_segment reach).2
  have align := MarkerHistory.stateAt_read path atK
  exact ⟨⟨_, v, invX, srcX⟩, step, laterFork e (List.mem_of_getElem? atK), align.1, align.2⟩

/-- The child of an attempt is not PID 1. -/
theorem child_ne_pid1 {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt}
    {tid : Tid} (inv : Invariant installed h s w)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid) :
    tid ≠ pid1 := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  rintro rfl
  exact Nat.lt_irrefl 1 lo

section walk
variable (stepP : StatusStep) (fresh : ForkFresh)
  {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
  {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
  (inv : Invariant installed h s w) (src : SourceFacts h s)
  (index : (monAt installed h).attempts[idx]? = some q) (emitted : q.emittedReply.isSome = true)
  (child : q.child = some tid) (pipe : q.pipes[2]? = some status)
  (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
  (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
include stepP fresh inv src index emitted child pipe split call who nr result

/-- `Good` at every cut of the suffix up to which the child has not exec'd. -/
theorem good_walk :
    ∀ k ≤ suffix.length, (∀ j y, j < k → suffix[j]? = some y → executed y tid = false) →
      Good (LoaderBefore tid suffix k) tid (MarkerHistory.stateAt fork.after suffix k).external := by
  have other := child_ne_pid1 inv index child
  intro k
  induction k with
  | zero =>
    intro _ _
    exact (fresh inv src index emitted child pipe split call who nr result).mono False.elim
  | succ k ih =>
    intro bound noExec
    have atK := List.getElem?_eq_getElem (show k < suffix.length by omega)
    obtain ⟨⟨pre, v, invX, srcX⟩, step, noFork, before, after⟩ :=
      edge_facts inv src index child split call who nr result atK
    have prev := ih (by omega) (fun j y lt at_ => noExec j y (by omega) at_)
    rw [before] at prev
    have gate := fun resumable => gate_at inv src index child split call who nr result atK
      (fun j y lt at_ => noExec j y (by omega) at_) resumable
    have dom := domain_at inv src index child split call who nr result atK
    have edge := stepP invX srcX other gate dom step noFork prev
    rw [after]
    refine edge.good.mono ?_
    rintro (⟨j, lt, y, at_, l⟩ | l)
    · exact ⟨j, by omega, y, at_, l⟩
    · exact ⟨k, by omega, _, atK, l⟩

/-- The status catalog at a suffix edge up to which the child has not exec'd. -/
theorem status_at {k : Nat} {e : Edge} (atK : suffix[k]? = some e)
    (noExec : ∀ j y, j < k → suffix[j]? = some y → executed y tid = false) :
    StatusEdge (LoaderBefore tid suffix k) tid e := by
  have other := child_ne_pid1 inv index child
  have bound := (List.getElem?_eq_some_iff.mp atK).1
  obtain ⟨⟨pre, v, invX, srcX⟩, step, noFork, before, _⟩ :=
    edge_facts inv src index child split call who nr result atK
  have prev := good_walk stepP fresh inv src index emitted child pipe split call who nr result k
    (by omega) noExec
  rw [before] at prev
  have gate := fun resumable => gate_at inv src index child split call who nr result atK noExec
    resumable
  have dom := domain_at inv src index child split call who nr result atK
  exact stepP invX srcX other gate dom step noFork prev

/-- An exit of the child by a signal other than SIGKILL is the loader's SIGSEGV, after a loader
death on the suffix. -/
theorem exit_loader {k : Nat} {e : Edge} (atK : suffix[k]? = some e)
    (noExec : ∀ j y, j < k → suffix[j]? = some y → executed y tid = false) {sig : Nat} {core : Bool}
    (dies : Event.exit tid.toProcessId (.killed sig core) ∈ e.events) (notKill : sig ≠ Signal.SIGKILL) :
    sig = Signal.SIGSEGV ∧ ∃ j ≤ k, ∃ y, suffix[j]? = some y ∧ LoaderEdge tid y := by
  have edge := status_at stepP fresh inv src index emitted child pipe split call who nr result atK
    noExec
  rcases (edge.exits _ dies).1 with kill | ⟨segv, _, l⟩
  · exact (notKill kill).elim
  · refine ⟨segv, ?_⟩
    rcases l with ⟨j, lt, y, at_, l⟩ | l
    · exact ⟨j, by omega, y, at_, l⟩
    · exact ⟨k, Nat.le_refl _, e, atK, l⟩

/-- After a loader death the child makes no outcome (up to its first exec, which is none). -/
theorem quiet_after_loader {j : Nat} {ℓ : Edge} (atJ : suffix[j]? = some ℓ)
    (loader : LoaderEdge tid ℓ) {m : Nat} {y : Edge} (atM : suffix[m]? = some y) (later : j < m)
    (noExec : ∀ i x, i < m → suffix[i]? = some x → executed x tid = false) :
    preExecObservation tid status y = none := by
  let cut := MarkerHistory.stateAt fork.after suffix
  have align {i : Nat} {x : Edge} (at_ : suffix[i]? = some x) :
      cut i = x.before ∧ cut (i + 1) = x.after :=
    let f := edge_facts inv src index child split call who nr result at_
    ⟨f.2.2.2.1, f.2.2.2.2⟩
  have first : ChildInExitPhase (cut (j + 1)).external tid := by
    rw [(align atJ).2]
    exact ((status_at stepP fresh inv src index emitted child pipe split call who nr result atJ
      (fun i x lt at_ => noExec i x (by omega) at_)).loader loader).1
  have carry : ∀ d, j + 1 ≤ d → d ≤ m → ChildInExitPhase (cut d).external tid := by
    intro d
    induction d with
    | zero => intro lo; omega
    | succ d ih =>
      intro lo hi
      by_cases atJ1 : d = j
      · subst atJ1; exact first
      · have bound : d < suffix.length := by
          have := (List.getElem?_eq_some_iff.mp atM).1; omega
        have atD := List.getElem?_eq_getElem bound
        rw [(align atD).2]
        apply (status_at stepP fresh inv src index emitted child pipe split call who nr result atD
          (fun i x lt at_ => noExec i x (by omega) at_)).exiting
        rw [← (align atD).1]
        exact ih (by omega) (by omega)
  have ex := carry m (by omega) (Nat.le_refl _)
  rw [(align atM).1] at ex
  exact quiet_of_exiting ex

/-- The group is present at a later cut, so at every earlier cut (no group appears). -/
theorem present_down (noExec : ∀ (j : Nat) y, suffix[j]? = some y → executed y tid = false) {a b : Nat}
    (le : a ≤ b) (bound : b ≤ suffix.length)
    (present : ((MarkerHistory.stateAt fork.after suffix b).external.process?
      tid.toProcessId).isSome = true) :
    ((MarkerHistory.stateAt fork.after suffix a).external.process? tid.toProcessId).isSome = true := by
  induction b with
  | zero => rwa [Nat.le_zero.mp le]
  | succ b ih =>
    by_cases same : a = b + 1
    · rwa [same]
    · have atB := List.getElem?_eq_getElem (show b < suffix.length by omega)
      obtain ⟨_, _, _, before, after⟩ := edge_facts inv src index child split call who nr result atB
      apply ih (by omega) (by omega)
      rw [before]
      apply (status_at stepP fresh inv src index emitted child pipe split call who nr result atB
        (fun j y _ at_ => noExec j y at_)).group
      rw [← after]
      exact present

/-- The child's task is present at a later cut, so at every earlier cut (no task appears). -/
theorem task_down (noExec : ∀ (j : Nat) y, suffix[j]? = some y → executed y tid = false) {a b : Nat}
    (le : a ≤ b) (bound : b ≤ suffix.length)
    (present : ((MarkerHistory.stateAt fork.after suffix b).external.task? tid).isSome = true) :
    ((MarkerHistory.stateAt fork.after suffix a).external.task? tid).isSome = true := by
  induction b with
  | zero => rwa [Nat.le_zero.mp le]
  | succ b ih =>
    by_cases same : a = b + 1
    · rwa [same]
    · have atB := List.getElem?_eq_getElem (show b < suffix.length by omega)
      obtain ⟨_, _, _, before, after⟩ := edge_facts inv src index child split call who nr result atB
      apply ih (by omega) (by omega)
      rw [before]
      apply (status_at stepP fresh inv src index emitted child pipe split call who nr result atB
        (fun j y _ at_ => noExec j y at_)).task
      rw [← after]
      exact present

/-- A published status stays published at every later cut where the group is present. -/
theorem published_up (noExec : ∀ (j : Nat) y, suffix[j]? = some y → executed y tid = false) {a b : Nat}
    (le : a ≤ b) (bound : b ≤ suffix.length) {st : ExitStatus}
    (published : ((MarkerHistory.stateAt fork.after suffix a).external.process?
      tid.toProcessId).bind Process.exitStatus = some st)
    (present : ((MarkerHistory.stateAt fork.after suffix b).external.process?
      tid.toProcessId).isSome = true) :
    ((MarkerHistory.stateAt fork.after suffix b).external.process?
      tid.toProcessId).bind Process.exitStatus = some st := by
  induction b with
  | zero => rwa [← Nat.le_zero.mp le]
  | succ b ih =>
    by_cases same : a = b + 1
    · rwa [← same]
    · have atB := List.getElem?_eq_getElem (show b < suffix.length by omega)
      obtain ⟨_, _, _, before, after⟩ := edge_facts inv src index child split call who nr result atB
      have edge := status_at stepP fresh inv src index emitted child pipe split call who nr result atB
        (fun j y _ at_ => noExec j y at_)
      have mid := ih (by omega) (by omega) (present_down stepP fresh inv src index emitted child
        pipe split call who nr result noExec (Nat.le_succ b) bound present)
      rw [before] at mid
      rw [after] at present ⊢
      exact edge.published st mid present

/-- With no exec of the child on the suffix, a SIGSEGV exit of the child on the suffix is what
every reap of the child in the attempt reports. -/
theorem published_of_exit (noExec : ∀ (j : Nat) y, suffix[j]? = some y → executed y tid = false)
    {k : Nat} {e : Edge} (atK : suffix[k]? = some e) {core : Bool}
    (dies : Event.exit tid.toProcessId (.killed Signal.SIGSEGV core) ∈ e.events) :
    ∀ x ∈ attemptEdges ⟨h, none⟩ q, Reaps tid x → ∀ p st,
      x.before.external.process? tid.toProcessId = some p → p.exitStatus = some st →
      ∃ core, st = .killed Signal.SIGSEGV core := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨_, _, noReap, _, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq index
    split call who nr result (by omega)
  intro x mem reaps p st found published
  obtain ⟨c', xcall, xwho, xnr, xres⟩ := reaps
  rw [split] at mem
  rcases List.mem_append.mp mem with early | late
  · exact (noReap x early c' _ xcall xwho xnr xres).elim
  rcases List.mem_cons.mp late with rfl | inSuffix
  · rw [call] at xcall
    cases xcall
    rw [nr] at xnr
    cases xnr
  obtain ⟨m, atM⟩ := List.mem_iff_getElem?.mp inSuffix
  have boundK := (List.getElem?_eq_some_iff.mp atK).1
  have boundM := (List.getElem?_eq_some_iff.mp atM).1
  have edgeK := status_at stepP fresh inv src index emitted child pipe split call who nr result atK
    (fun j y _ at_ => noExec j y at_)
  obtain ⟨_, _, _, beforeK, afterK⟩ := edge_facts inv src index child split call who nr result atK
  obtain ⟨_, _, _, beforeM, afterM⟩ := edge_facts inv src index child split call who nr result atM
  obtain ⟨_, pubK, taskK, groupK⟩ := edgeK.exits _ dies
  rw [← afterK] at pubK
  rw [← beforeK] at taskK groupK
  by_cases order : k < m
  · -- the reap comes later: the status is published at the exit and stays published
    have presM : ((MarkerHistory.stateAt fork.after suffix m).external.process?
        tid.toProcessId).isSome = true := by rw [beforeM, found]; rfl
    have presK1 := present_down stepP fresh inv src index emitted child pipe split call who nr
      result noExec (show k + 1 ≤ m by omega) (by omega) presM
    have pubM := published_up stepP fresh inv src index emitted child pipe split call who nr result
      noExec (show k + 1 ≤ m by omega) (by omega) (pubK presK1) presM
    rw [beforeM, found] at pubM
    simp only [Option.bind_some, published, Option.some.injEq] at pubM
    exact ⟨core, pubM⟩
  · -- the reap comes first or on the exit edge: a published status means the child's task is gone
    -- before the reap, but it is present before the exit
    have g := good_walk stepP fresh inv src index emitted child pipe split call who nr result m
      (by omega) (fun j y _ at_ => noExec j y at_)
    have taskM := task_down stepP fresh inv src index emitted child pipe split call who nr result
      noExec (show m ≤ k by omega) (by omega) taskK
    rw [beforeM] at g taskM
    have pub' := published
    simp only [Process.exitStatus] at pub'
    obtain ⟨l, hl, _⟩ := Option.map_eq_some_iff.mp pub'
    rw [g.zombie p l found hl] at taskM
    cases taskM

/-- Window 1: with no outcome on the suffix, a non-SIGKILL death of the child is the loader's. -/
theorem window_pending (readEmpty : ReadEmpty) (path : PreExecExecPath) (statusFill : StatusFill)
    (outputFill : OutputFill) (pending : firstPreExecOutcome tid status suffix = none) :
    FatalOnlyKill ⟨h, none⟩ q tid suffix := by
  intro e mem sig core dies
  by_cases kill : sig = Signal.SIGKILL
  · exact .inl kill
  right
  have noExec : ∀ (j : Nat) y, suffix[j]? = some y → executed y tid = false :=
    fun _ y at_ => no_exec pending y (List.mem_of_getElem? at_)
  obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨segv, j, _, ℓ, atJ, loader⟩ := exit_loader stepP fresh inv src index emitted child pipe
    split call who nr result atK (fun j y _ at_ => noExec j y at_) dies kill
  subst segv
  exact loaderDeathFor_of_edge readEmpty path statusFill outputFill inv src index emitted child pipe
    split call who nr result pending ⟨ℓ, List.mem_of_getElem? atJ, loader⟩ ⟨e, mem, core, dies⟩
    (published_of_exit stepP fresh inv src index emitted child pipe split call who nr result noExec
      atK dies)

/-- Window 2: up to and at the first outcome, the child dies only of SIGKILL. -/
theorem window_outcome : ∀ earlier edge later o, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, preExecObservation tid status x = none) →
    preExecObservation tid status edge = some o → FatalOnlyKill ⟨h, none⟩ q tid (earlier ++ [edge]) := by
  intro earlier edge later o cut quiet outcome e mem sig core dies
  by_cases kill : sig = Signal.SIGKILL
  · exact .inl kill
  exfalso
  have atE (j : Nat) (y : Edge) (at_ : earlier[j]? = some y) : suffix[j]? = some y := by
    rw [cut, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_
  have atM : suffix[earlier.length]? = some edge := by rw [cut]; simp
  have noExec (j : Nat) (y : Edge) (lt : j < earlier.length) (at_ : suffix[j]? = some y) :
      executed y tid = false := by
    have inE : earlier[j]? = some y := by
      rw [cut, List.getElem?_append_left lt] at at_; exact at_
    have none_ := quiet y (List.mem_of_getElem? inE)
    cases ex : executed y tid with
    | false => rfl
    | true => simp [preExecObservation, ex] at none_
  obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp mem
  have kLe : k ≤ earlier.length := by
    have := (List.getElem?_eq_some_iff.mp atK).1; simp at this; omega
  have atKs : suffix[k]? = some e := by
    rcases Nat.lt_or_eq_of_le kLe with lt | rfl
    · rw [List.getElem?_append_left (by simpa using lt)] at atK; exact atE k e atK
    · rw [List.getElem?_append_right (Nat.le_refl _)] at atK; simp at atK; rw [← atK]; exact atM
  obtain ⟨_, j, jk, ℓ, atJ, loader⟩ := exit_loader stepP fresh inv src index emitted child pipe
    split call who nr result atKs (fun j y lt at_ => noExec j y (by omega) at_) dies kill
  rcases Nat.lt_or_eq_of_le (Nat.le_trans jk kLe) with lt | same
  · rw [quiet_after_loader stepP fresh inv src index emitted child pipe split call who nr result atJ
      loader atM lt noExec] at outcome
    cases outcome
  · subst same
    cases Option.some.inj (atJ.symm.trans atM)
    have edgeJ := status_at stepP fresh inv src index emitted child pipe split call who nr result atJ
      noExec
    rw [quiet_of_loader loader (edgeJ.loader loader).2] at outcome
    cases outcome

/-- Window 3: after a failed reporter write, the child dies only of SIGKILL. -/
theorem window_reporter (reporter : ReporterFinal) : ∀ earlier edge later, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, preExecObservation tid status x = none) →
    preExecObservation tid status edge = some .reporterBlocked → FatalOnlyKill ⟨h, none⟩ q tid later := by
  intro earlier edge later cut quiet blocked e mem sig core dies
  by_cases kill : sig = Signal.SIGKILL
  · exact .inl kill
  exfalso
  have final := reporter inv src index emitted child pipe split call who nr result
  let m := earlier.length
  have atM : suffix[m]? = some edge := by rw [cut]; simp [m]
  have edgeQuiet : executed edge tid = false := by
    cases ex : executed edge tid with
    | false => rfl
    | true => simp [preExecObservation, ex] at blocked
  have noExec (j : Nat) (y : Edge) (at_ : suffix[j]? = some y) : executed y tid = false := by
    rcases Nat.lt_trichotomy j m with lt | same | gt
    · have inE : earlier[j]? = some y := by
        rw [cut, List.getElem?_append_left lt] at at_; exact at_
      have none_ := quiet y (List.mem_of_getElem? inE)
      cases ex : executed y tid with
      | false => rfl
      | true => simp [preExecObservation, ex] at none_
    · subst same; cases Option.some.inj (atM.symm.trans at_); exact edgeQuiet
    · exact (final m j edge y atM blocked gt at_).1
  obtain ⟨k', atK'⟩ := List.mem_iff_getElem?.mp mem
  have atK : suffix[m + 1 + k']? = some e := by
    rw [cut, List.getElem?_append_right (by simp [m]; omega)]
    simp [m, Nat.add_assoc, Nat.add_sub_cancel_left]
    simpa [Nat.add_comm] using atK'
  obtain ⟨_, j, jk, ℓ, atJ, loader⟩ := exit_loader stepP fresh inv src index emitted child pipe
    split call who nr result atK (fun j y _ at_ => noExec j y at_) dies kill
  rcases Nat.lt_trichotomy j m with lt | same | gt
  · rw [quiet_after_loader stepP fresh inv src index emitted child pipe split call who nr result atJ
      loader atM lt (fun i x _ at_ => noExec i x at_)] at blocked
    cases blocked
  · subst same
    cases Option.some.inj (atJ.symm.trans atM)
    rw [quiet_of_loader loader edgeQuiet] at blocked
    cases blocked
  · exact (final m j edge ℓ atM blocked gt atJ).2 loader

/-- The three windows, from the source facts. -/
theorem fatalOnlyKills_core (readEmpty : ReadEmpty) (path : PreExecExecPath)
    (statusFill : StatusFill) (outputFill : OutputFill) (reporter : ReporterFinal) :
    OutcomeWindows (FatalOnlyKill ⟨h, none⟩ q tid) tid status suffix :=
  ⟨window_pending stepP fresh inv src index emitted child pipe split call who nr result readEmpty path
      statusFill outputFill,
    window_outcome stepP fresh inv src index emitted child pipe split call who nr result,
    window_reporter stepP fresh inv src index emitted child pipe split call who nr result reporter⟩

end walk

/-- `FatalOnlyKills` from the catalog premises (the `Invariant` form, through `inv.sourceFacts`). -/
theorem fatalOnlyKills_of (readEmpty : ReadEmpty) (path : PreExecExecPath)
    (statusFill : StatusFill) (outputFill : OutputFill) (stepP : StatusStep) (fresh : ForkFresh)
    (reporter : ReporterFinal) : FatalOnlyKills := by
  intro h s w idx q tid status prior fork suffix c inv index emitted child pipe split call who nr result
  exact fatalOnlyKills_core stepP fresh inv inv.sourceFacts index emitted child pipe split call who nr
    result readEmpty path statusFill outputFill reporter

end ProvableZdr.Gate.Proof.KfSigkill
