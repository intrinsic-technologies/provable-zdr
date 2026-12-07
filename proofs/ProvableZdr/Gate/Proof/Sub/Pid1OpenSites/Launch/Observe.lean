import ProvableZdr.Gate.Proof.Engine
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Effect
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Silent

/-! # The monitor across a PID-1 call at the launch site

`observe` (`Spec/Gate/Observation.lean`) on an edge that completes or blocks a launch call of
PID 1, with no socket output and the NSM log kept, is the monitor's `requestStep` on the active
attempt (`observe_launch`). Each arm of `requestStep` then gives an `Outcome`: the monitor after
the edge is the monitor before it with the active attempt updated by `f`, the session fed at most
one input, and the position advanced. An `Outcome` keeps `valid`, so the lemmas below are the
forward form of the monitor's checks: the premises are what the monitor tests, the conclusion is
that it accepts.

The premises of the arms for `fork`, `kill`, `wait4` and the sink reads are the rows of
`Interface.lean` (`ForkRow`, `KillRow`, `WaitRow`, `ReadRow`), so one row serves both this file
and the transports of slice B. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls

open Lean in
local macro "obsFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

/-! ## The monitor's helpers under an active attempt -/

/-- The monitor after one more edge. -/
theorem monAt_snoc (h : List Edge) (e : Edge) :
    monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
  simp [monAt, monitor, List.foldl_append]

/-- With an attempt active, `modifyAttempt` updates that attempt. -/
theorem modifyAttempt_active {a : Monitor} {i : Nat} (f : Attempt → Attempt)
    (active : a.active = some i) :
    (obsFn% modifyAttempt) a f = {a with attempts := a.attempts.modify i f} := by
  rw [obsFn% modifyAttempt.eq_def, active]

/-- With an attempt active, an input other than a completed send only steps the session. -/
theorem feed_active {a : Monitor} {i : Nat} {input : Input} (active : a.active = some i)
    (other : ∀ complete, input ≠ .sent complete) :
    (obsFn% feed) a input = {a with session := step a.session input} := by
  rw [obsFn% feed.eq_def]
  simp only [Id.run, pure, active, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> rfl

/-! ## `observe` on a launch call -/

/-- The monitor's check on a `write` before it looks at the result: the file is the input pipe of
an attempt without a clock sample. -/
def WriteCheck (e : Edge) (c : Call) (q : Attempt) : Prop :=
  ∀ f, e.callFile c = some f → ∃ id, f.target = .pipe id ∧ q.pipes[0]? = some id ∧ q.t = none

/-- The monitor's check on a `kill` before it looks at the result. -/
def KillCheck (e : Edge) (c : Call) (q : Attempt) : Prop :=
  ∃ tid, KillTarget e c q tid ∧ (q.killSleep = true ∨ q.cleanupNeeded = true)

/-- A launch call of PID 1 under the active attempt `q`, on an edge without socket output and
with the NSM log kept: the monitor runs its two checks and then `requestStep`. A call that has
not returned leaves the monitor as it was. -/
theorem observe_launch {a : Monitor} {e : Edge} {c : Call} {i : Nat} {q : Attempt}
    (quiet : e.events.filterMap installed.vsock.output = [])
    (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (call : e.call = some c) (tid : c.tid = pid1)
    (active : a.active = some i) (found : a.attempts[i]? = some q)
    (number : c.nr ∈ launchNumbers)
    (pipes : c.nr = 0 → ∀ f, e.callFile c = some f → ∃ id, f.target = .pipe id)
    (write : c.nr = 1 → WriteCheck e c q)
    (kill : c.nr = 62 → KillCheck e c q)
    (sleep : c.nr = 230 → a.session.phase ≠ .retryTruncate) :
    observe installed a e =
      match c.result with
      | none => a
      | some n => (obsFn% requestStep) a q e c n := by
  obtain ⟨who, nr, args, result⟩ := c
  change who = pid1 at tid
  subst tid
  have noPeer : ((none : Option (Nat × Nat)) == some (3, 5000)) = false := by decide
  -- A read or a write of a pipe has no socket peer.
  have peer : nr = 0 ∨ nr = 1 → (e.callFile ⟨pid1, nr, args, result⟩).bind
      (installed.vsock.peer e.before) = none := by
    intro which
    cases file : e.callFile ⟨pid1, nr, args, result⟩ with
    | none => rfl
    | some f =>
      rcases which with zero | one
      · obtain ⟨id, pipe⟩ := pipes zero f file
        exact peer_pipe _ pipe
      · obtain ⟨id, pipe, _⟩ := write one f file
        exact peer_pipe _ pipe
  -- The monitor's test on a `kill`.
  have target : nr = 62 → Option.any (fun x : Attempt => x.kill.isNone && x.waited.isNone &&
      !x.waitFailed && (x.killSleep || x.cleanupNeeded) && args.arg2 == 9 &&
      x.child.any (fun t => args.arg1 == BitVec.ofNat 64 t.val &&
        (e.before.external.process? t.toProcessId).any (fun p => p.parentThread == some pid1)))
      (some q) = true := by
    intro which
    obtain ⟨tid, ⟨child, arg, signal, first, unwaited, waitOk, p, proc, parent⟩, slept⟩ := kill which
    change args.arg1 = _ at arg
    change args.arg2 = 9 at signal
    have armed : (q.killSleep || q.cleanupNeeded) = true := by
      rcases slept with yes | yes <;> simp [yes]
    simp [child, arg, signal, first, unwaited, waitOk, proc, parent, armed]
  unfold observe
  rw [quiet, nsm_silent nsm]
  dsimp only [Id.run, pure, bind]
  rw [List.forIn_nil, List.forIn_nil, call]
  simp only [launchNumbers, List.mem_cons, List.mem_nil_iff, or_false] at number
  cases result with
  | none =>
    rcases number with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
        List.forIn_nil, Bool.false_and, Bool.or_false,
        Bool.false_or, Nat.reduceBEq, ↓reduceIte, Option.bind_some]
      try dsimp only [pure]
      try simp only [Option.bind_some, active, found, Option.isNone_some, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    all_goals first | rfl | skip
    · -- a blocked write
      cases file : e.callFile ⟨pid1, 1, args, none⟩ with
      | none => rfl
      | some f =>
        obtain ⟨id, pipe, first, time⟩ := write rfl f file
        simp only [pipe, Option.any_some, first, time, beq_self_eq_true, Option.isNone_none,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · -- a kill does not block, but the test precedes the result
      simp only [target rfl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | some n =>
    rcases number with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
        List.forIn_nil, Bool.false_and, Bool.or_false,
        Bool.false_or, Nat.reduceBEq, ↓reduceIte, Option.bind_some]
      dsimp only [pure]
      simp only [Option.bind_some, active, found, ite_self, Option.isNone_some, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    · -- read
      rw [peer (.inl rfl)]
      simp only [noPeer, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · -- write
      have quietPeer := peer (.inr rfl)
      cases file : e.callFile ⟨pid1, 1, args, some n⟩ with
      | none =>
        simp only [noPeer, Option.bind_none, Bool.false_eq_true, ↓reduceIte]
        split <;> rfl
      | some f =>
        obtain ⟨id, pipe, first, time⟩ := write rfl f file
        rw [file] at quietPeer
        simp only [Option.bind_some] at quietPeer
        simp only [pipe, Option.bind_some, quietPeer, noPeer, Option.any_some, first, time,
          beq_self_eq_true, Option.isNone_none, Bool.and_self, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · -- kill
      simp only [target rfl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · -- sleep
      have awake := sleep rfl
      split
      · exact (awake ‹_›).elim
      · rfl
    · split <;> rfl

/-- A launch call that has not returned, other than a `write` or a `kill`: the monitor makes no
test on it and stays as it was. -/
theorem observe_blocked {a : Monitor} {e : Edge} {c : Call} {i : Nat} {q : Attempt}
    (quiet : e.events.filterMap installed.vsock.output = [])
    (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (call : e.call = some c) (tid : c.tid = pid1)
    (active : a.active = some i) (found : a.attempts[i]? = some q)
    (number : c.nr ∈ [0, 3, 57, 61, 230, 293]) (result : c.result = none) :
    observe installed a e = a := by
  obtain ⟨who, nr, args, res⟩ := c
  change who = pid1 at tid
  change res = none at result
  subst tid result
  unfold observe
  rw [quiet, nsm_silent nsm]
  dsimp only [Id.run, pure, bind]
  rw [List.forIn_nil, List.forIn_nil, call]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at number
  rcases number with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
      List.forIn_nil, Bool.false_and, Bool.or_false,
      Bool.false_or, Nat.reduceBEq, ↓reduceIte]
    try dsimp only [pure]
    try simp only [Option.bind_some, active, found, Option.isNone_some, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  all_goals first | rfl | skip

/-! ## Outcomes -/

/-- The monitor `a` after a launch call: the attempt `i` updated by `f`, the session fed `input`
if there is one, the terminal-kill flag raised if `kill`, and the position advanced. -/
def advanced (a : Monitor) (i : Nat) (f : Attempt → Attempt) (input : Option Input)
    (kill : Bool) : Monitor :=
  { a with
    attempts := a.attempts.modify i f
    session := match input with
      | none => a.session
      | some x => step a.session x
    terminalKill := bif kill then true else a.terminalKill
    pos := a.pos + 1 }

/-- The monitor's verdict on the edge `e` after the history `h`: it accepts the call, updates the
active attempt `i` by `f` and feeds the session `input`. -/
def Outcome (h : List Edge) (e : Edge) (i : Nat) (f : Attempt → Attempt) (input : Option Input)
    (kill : Bool) : Prop :=
  monAt installed (h ++ [e]) = advanced (monAt installed h) i f input kill

namespace Outcome
variable {h : List Edge} {e : Edge} {i : Nat} {f : Attempt → Attempt} {input : Option Input}
  {kill : Bool}

theorem valid (o : Outcome h e i f input kill) :
    (monAt installed (h ++ [e])).valid = (monAt installed h).valid := by rw [o]; rfl

theorem attempts (o : Outcome h e i f input kill) :
    (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts.modify i f := by
  rw [o]; rfl

theorem active (o : Outcome h e i f input kill) :
    (monAt installed (h ++ [e])).active = (monAt installed h).active := by rw [o]; rfl

theorem truncateAttempted (o : Outcome h e i f input kill) :
    (monAt installed (h ++ [e])).truncateAttempted = (monAt installed h).truncateAttempted := by
  rw [o]; rfl

theorem session_kept (o : Outcome h e i f none kill) :
    (monAt installed (h ++ [e])).session = (monAt installed h).session := by rw [o]; rfl

theorem session_fed {x : Input} (o : Outcome h e i f (some x) kill) :
    (monAt installed (h ++ [e])).session = step (monAt installed h).session x := by rw [o]; rfl

end Outcome

/-- What the monitor tests before it dispatches on the call number. -/
structure Checks (a : Monitor) (e : Edge) (c : Call) (q : Attempt) : Prop where
  number : c.nr ∈ launchNumbers
  read : c.nr = 0 → ∀ f, e.callFile c = some f → ∃ id, f.target = .pipe id
  write : c.nr = 1 → WriteCheck e c q
  kill : c.nr = 62 → KillCheck e c q
  sleep : c.nr = 230 → a.session.phase ≠ .retryTruncate

/-- The monitor after a returned launch call is the result of `requestStep`, one position on. -/
theorem monAt_request {h : List Edge} {e : Edge} {c : Call} {i : Nat} {q : Attempt} {n : Int}
    (s : Silent h e c i q) (checks : Checks (monAt installed h) e c q)
    (result : c.result = some n) :
    monAt installed (h ++ [e]) =
      {(obsFn% requestStep) (monAt installed h) q e c n with
        pos := (monAt installed h).pos + 1} := by
  rw [monAt_snoc, observe_launch s.quiet s.nsm s.step.call s.step.tid s.step.active.1
    s.step.active.2 checks.number checks.read checks.write checks.kill checks.sleep, result]

/-- The monitor after a launch call that has not returned: unchanged, one position on. -/
theorem monAt_blocked {h : List Edge} {e : Edge} {c : Call} {i : Nat} {q : Attempt}
    (s : Silent h e c i q) (checks : Checks (monAt installed h) e c q)
    (result : c.result = none) :
    monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
  rw [monAt_snoc, observe_launch s.quiet s.nsm s.step.call s.step.tid s.step.active.1
    s.step.active.2 checks.number checks.read checks.write checks.kill checks.sleep, result]

private theorem modify_id {α : Type} (xs : Array α) (i : Nat) : xs.modify i id = xs := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_modify]
  split <;> simp

/-- The four shapes a `requestStep` arm returns, as `advanced`. -/
theorem keep_shape (a : Monitor) (i : Nat) :
    ({a with pos := a.pos + 1} : Monitor) = advanced a i id none false := by
  simp only [advanced, modify_id, Bool.cond_false]

theorem modify_shape {a : Monitor} {i : Nat} (f : Attempt → Attempt) (active : a.active = some i) :
    ({(obsFn% modifyAttempt) a f with pos := a.pos + 1} : Monitor) = advanced a i f none false := by
  rw [modifyAttempt_active f active]; rfl

theorem feed_shape {a : Monitor} {i : Nat} {x : Input} (active : a.active = some i)
    (other : ∀ complete, x ≠ .sent complete) :
    ({(obsFn% feed) a x with pos := a.pos + 1} : Monitor) = advanced a i id (some x) false := by
  rw [feed_active active other]
  simp only [advanced, modify_id, Bool.cond_false]

theorem modify_feed_shape {a : Monitor} {i : Nat} {x : Input} (f : Attempt → Attempt)
    (active : a.active = some i) (other : ∀ complete, x ≠ .sent complete) :
    ({(obsFn% feed) ((obsFn% modifyAttempt) a f) x with pos := a.pos + 1} : Monitor) =
      advanced a i f (some x) false := by
  rw [modifyAttempt_active f active,
    feed_active (a := {a with attempts := a.attempts.modify i f}) (i := i) active other]
  rfl

theorem modify_kill_feed_shape {a : Monitor} {i : Nat} {x : Input} (f : Attempt → Attempt)
    (active : a.active = some i) (other : ∀ complete, x ≠ .sent complete) :
    ({(obsFn% feed) {(obsFn% modifyAttempt) a f with terminalKill := true} x with
        pos := a.pos + 1} : Monitor) = advanced a i f (some x) true := by
  rw [modifyAttempt_active f active, feed_active
    (a := {a with attempts := a.attempts.modify i f, terminalKill := true}) (i := i) active other]
  rfl

/-! ## The arms -/

section Arms
variable {h : List Edge} {e : Edge} {c : Call} {i : Nat} {q : Attempt} {n : Int}

/-- A launch call that has not returned leaves the monitor as it was. -/
theorem blocked_outcome (s : Silent h e c i q) (checks : Checks (monAt installed h) e c q)
    (result : c.result = none) : Outcome h e i id none false := by
  unfold Outcome
  rw [monAt_blocked s checks result]
  exact keep_shape _ _

/-- The same without the monitor's tests: a `read`, `wait4` or `clock_nanosleep` that has not
returned (or any other call but `write` and `kill`). -/
theorem pending_outcome (s : Silent h e c i q) (number : c.nr ∈ [0, 3, 57, 61, 230, 293])
    (result : c.result = none) : Outcome h e i _root_.id none false := by
  unfold Outcome
  rw [monAt_snoc, observe_blocked s.quiet s.nsm s.step.call s.step.tid s.step.active.1
    s.step.active.2 number result]
  exact keep_shape _ _

private theorem checks_of_number {a : Monitor} (number : c.nr ∈ [3, 57, 61, 293]) :
    Checks a e c q := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at number
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rcases number with nr | nr | nr | nr <;> simp [nr, launchNumbers]

/-! ### `pipe2` -/

/-- A failed `pipe2` marks the setup as failed. -/
theorem pipe2_failed_outcome {keys : Keys} {j : Nat} (s : Silent h e c i q) (nr : c.nr = 293)
    (result : c.result = some n) (phase : (monAt installed h).session.phase = .starting keys j)
    (room : q.pipes.size < 3) (flags : c.args.arg2 = 0x80000) (failed : n < 0) :
    Outcome h e i (fun x => {x with setupFailed := true}) none false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% modifyAttempt) (monAt installed h) fun x => {x with setupFailed := true} := by
    rw [obsFn% requestStep.eq_def]
    simp [nr, phase, Nat.not_le.mpr room, flags, failed]
  unfold Outcome
  rw [monAt_request s (checks_of_number (by simp [nr])) result, step]
  exact modify_shape _ s.step.active.1

/-- A `pipe2` that returns zero adds the pipe it created to the attempt. -/
theorem pipe2_created_outcome {keys : Keys} {j : Nat} {id : PipeId} (s : Silent h e c i q)
    (nr : c.nr = 293) (result : c.result = some n)
    (phase : (monAt installed h).session.phase = .starting keys j) (room : q.pipes.size < 3)
    (flags : c.args.arg2 = 0x80000) (ok : 0 ≤ n) (made : createdPipe e c = some id) :
    Outcome h e i (fun x => {x with pipes := x.pipes.push id}) none false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% modifyAttempt) (monAt installed h) fun x => {x with pipes := x.pipes.push id} := by
    rw [obsFn% requestStep.eq_def]
    simp [nr, phase, Nat.not_le.mpr room, flags, Int.not_lt.mpr ok, made]
  unfold Outcome
  rw [monAt_request s (checks_of_number (by simp [nr])) result, step]
  exact modify_shape _ s.step.active.1

/-! ### `fork` -/

/-- `fork`: the child's tid, or the failure, enters the attempt and the session takes the
result. -/
theorem fork_outcome {f : Attempt → Attempt} (s : Silent h e c i q) (nr : c.nr = 57)
    (result : c.result = some n) (row : ForkRow e c (monAt installed h) q n f) :
    Outcome h e i f (some (.forkResult (decide (n > 0)))) false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% feed) ((obsFn% modifyAttempt) (monAt installed h) f)
        (.forkResult (decide (n > 0))) := by
    cases row with
    | fork phase nonzero sampled child =>
      have time : q.t.isNone = false := by
        cases t : q.t <;> simp [t] at sampled ⊢
      rw [obsFn% requestStep.eq_def]
      simp [nr, phase, nonzero, time, child]
  unfold Outcome
  rw [monAt_request s (checks_of_number (by simp [nr])) result, step]
  exact modify_feed_shape f s.step.active.1 (by intro _ sent; cases sent)

/-! ### `clock_nanosleep` to the kill deadline -/

/-- What the monitor tests on the deadline sleep: the session waits to kill, and the call sleeps
on the monotonic clock to the absolute kill deadline of the attempt's clock sample. -/
structure SleepCheck (a : Monitor) (e : Edge) (c : Call) (q : Attempt) (killAt : Nat) : Prop where
  phase : ∃ keys j k r, a.session.phase = .waitingToKill keys j k r
  sampled : ∃ t replyAt, q.t = some t ∧
    requestDeadlines t a.session.lifetimeMs = some (killAt, replyAt)
  clock : c.args.arg1 = 1
  absolute : c.args.arg2 = 1
  timer : timespec e.before c.args.arg3 = some killAt

private theorem sleep_checks {a : Monitor} {killAt : Nat} (nr : c.nr = 230)
    (check : SleepCheck a e c q killAt) : Checks a e c q := by
  obtain ⟨keys, j, k, r, phase⟩ := check.phase
  exact ⟨by simp [nr, launchNumbers], by simp [nr], by simp [nr], by simp [nr],
    fun _ retry => by rw [phase] at retry; cases retry⟩

/-- An interrupted deadline sleep changes nothing; PID 1 sleeps again. -/
theorem sleep_interrupted_outcome {killAt : Nat} (s : Silent h e c i q) (nr : c.nr = 230)
    (result : c.result = some n) (check : SleepCheck (monAt installed h) e c q killAt)
    (interrupted : n = -4) : Outcome h e i id none false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n = monAt installed h := by
    obtain ⟨⟨keys, j, k, r, phase⟩, ⟨t, replyAt, time, deadlines⟩, clock, absolute, timer⟩ := check
    rw [obsFn% requestStep.eq_def]
    simp [nr, phase, time, deadlines, clock, absolute, timer, interrupted]
  unfold Outcome
  rw [monAt_request s (sleep_checks nr check) result, step]
  exact keep_shape _ _

/-- A failed deadline sleep is fatal and leaves the child to the cleanup. -/
theorem sleep_failed_outcome {killAt : Nat} (s : Silent h e c i q) (nr : c.nr = 230)
    (result : c.result = some n) (check : SleepCheck (monAt installed h) e c q killAt)
    (failed : n ≠ 0) (other : n ≠ -4) :
    Outcome h e i (fun x => {x with cleanupNeeded := true}) (some .fatal) false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% feed) ((obsFn% modifyAttempt) (monAt installed h)
        fun x => {x with cleanupNeeded := true}) .fatal := by
    obtain ⟨⟨keys, j, k, r, phase⟩, ⟨t, replyAt, time, deadlines⟩, clock, absolute, timer⟩ := check
    rw [obsFn% requestStep.eq_def]
    simp [nr, phase, time, deadlines, clock, absolute, timer, failed, other]
  unfold Outcome
  rw [monAt_request s (sleep_checks nr check) result, step]
  exact modify_feed_shape _ s.step.active.1 (by intro _ sent; cases sent)

/-- The deadline sleep returns: the attempt records it and the session wakes at the deadline. -/
theorem sleep_woken_outcome {killAt : Nat} (s : Silent h e c i q) (nr : c.nr = 230)
    (result : c.result = some n) (check : SleepCheck (monAt installed h) e c q killAt)
    (woken : n = 0) :
    Outcome h e i (fun x => {x with killSleep := true}) (some (.wake killAt)) false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% feed) ((obsFn% modifyAttempt) (monAt installed h)
        fun x => {x with killSleep := true}) (.wake killAt) := by
    obtain ⟨⟨keys, j, k, r, phase⟩, ⟨t, replyAt, time, deadlines⟩, clock, absolute, timer⟩ := check
    rw [obsFn% requestStep.eq_def]
    simp [nr, phase, time, deadlines, clock, absolute, timer, woken]
  unfold Outcome
  rw [monAt_request s (sleep_checks nr check) result, step]
  exact modify_feed_shape _ s.step.active.1 (by intro _ sent; cases sent)

/-! ### `kill` -/

private theorem kill_checks {a : Monitor} {f : Attempt → Attempt} (nr : c.nr = 62)
    (row : KillRow e c a q n f) : Checks a e c q := by
  refine ⟨by simp [nr, launchNumbers], by simp [nr], by simp [nr], fun _ => ?_, by simp [nr]⟩
  cases row with
  | deadline target _ slept _ => exact ⟨_, target, .inl slept⟩
  | cleanup target needed => exact ⟨_, target, .inr needed⟩

/-- `kill`: the result enters the attempt. In cleanup the kill is terminal and the session takes
a fatal input; after the deadline sleep the session stays collecting. -/
theorem kill_outcome {f : Attempt → Attempt} (s : Silent h e c i q) (nr : c.nr = 62)
    (result : c.result = some n) (row : KillRow e c (monAt installed h) q n f) :
    Outcome h e i f (if q.cleanupNeeded = true then some .fatal else none) q.cleanupNeeded := by
  have checks := kill_checks nr row
  unfold Outcome
  rw [monAt_request s checks result]
  cases row with
  | deadline target calm slept phase =>
    obtain ⟨child, arg, signal, first, unwaited, waitOk, _⟩ := target
    have step : (obsFn% requestStep) (monAt installed h) q e c n =
        (obsFn% modifyAttempt) (monAt installed h) fun x => {x with kill := some n} := by
      rw [obsFn% requestStep.eq_def]
      simp [nr, phase, child, arg, signal, first, unwaited, waitOk, calm, slept]
    rw [step, calm]
    exact modify_shape _ s.step.active.1
  | cleanup target needed =>
    obtain ⟨child, arg, signal, first, unwaited, waitOk, _⟩ := target
    have step : (obsFn% requestStep) (monAt installed h) q e c n =
        (obsFn% feed) {(obsFn% modifyAttempt) (monAt installed h)
          fun x => {x with kill := some n, cleanupKilled := true} with terminalKill := true}
          .fatal := by
      rw [obsFn% requestStep.eq_def]
      simp [nr, child, arg, signal, first, unwaited, waitOk, needed]
    rw [step, needed]
    exact modify_kill_feed_shape _ s.step.active.1 (by intro _ sent; cases sent)

/-! ### `wait4` -/

/-- `wait4`: an error is recorded and fed to the session; a collected child's status enters the
attempt. -/
theorem wait_outcome {f : Attempt → Attempt} (s : Silent h e c i q) (nr : c.nr = 61)
    (result : c.result = some n) (row : WaitRow e c (monAt installed h) q n f) :
    Outcome h e i f (if n < 0 then some .waitError else none) false := by
  unfold Outcome
  rw [monAt_request s (checks_of_number (by simp [nr])) result]
  cases row with
  | failed negative =>
    have step : (obsFn% requestStep) (monAt installed h) q e c n =
        (obsFn% feed) ((obsFn% modifyAttempt) (monAt installed h)
          fun x => {x with waitFailed := true}) .waitError := by
      rw [obsFn% requestStep.eq_def]
      simp [nr, negative]
    rw [step, ite_eq_left negative]
    exact modify_feed_shape _ s.step.active.1 (by intro _ sent; cases sent)
  | @collected tid status child value arg options copied =>
    have positive : ¬ n < 0 := by rw [value]; exact Int.not_lt.mpr (Int.natCast_nonneg _)
    have step : (obsFn% requestStep) (monAt installed h) q e c n =
        (obsFn% modifyAttempt) (monAt installed h)
          fun x => {x with waited := some (UInt32.ofNat (little status))} := by
      have cast : ¬ ((tid.val : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      rw [obsFn% requestStep.eq_def]
      simp [nr, cast, child, value, arg, options, copied]
    rw [step, ite_eq_right positive]
    exact modify_shape _ s.step.active.1

/-- A `wait4` that returns anything but the attempt's child, or was not the plain wait for it,
is fatal. -/
theorem wait_mismatch_outcome {tid : Tid} (s : Silent h e c i q) (nr : c.nr = 61)
    (result : c.result = some n) (nonneg : 0 ≤ n) (child : q.child = some tid)
    (mismatch : ¬ (n = Int.ofNat tid.val ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧
      c.args.arg3 = 0)) :
    Outcome h e i id (some .fatal) false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% feed) (monAt installed h) .fatal := by
    rw [obsFn% requestStep.eq_def]
    simp only [nr, Int.not_lt.mpr nonneg, child]
    simp only [Id.run, pure, ↓reduceIte]
    split
    · rfl
    · rename_i fine
      have fine' : (n = ↑tid.val ∧ c.args.arg1 = BitVec.ofNat 64 tid.val) ∧ c.args.arg3 = 0 := by
        simpa [bne, Bool.or_eq_true, not_or] using fine
      exact (mismatch ⟨fine'.1.1, fine'.1.2, fine'.2⟩).elim
  unfold Outcome
  rw [monAt_request s (checks_of_number (by simp [nr])) result, step]
  exact feed_shape s.step.active.1 (by intro _ sent; cases sent)

/-! ### `read` of a sink pipe -/

private theorem read_checks {a : Monitor} {id : PipeId} {bytes : ByteArray} (nr : c.nr = 0)
    (read : SinkRead e c q n id bytes) : Checks a e c q := by
  obtain ⟨⟨f, file, pipe⟩, _⟩ := read
  refine ⟨by simp [nr, launchNumbers], fun _ g found => ⟨id, ?_⟩, by simp [nr], by simp [nr],
    by simp [nr]⟩
  rw [file] at found
  cases found
  exact pipe

/-- The marker read: at most one byte from the status pipe enters the attempt. -/
theorem marker_read_outcome {id : PipeId} {bytes : ByteArray} (s : Silent h e c i q)
    (nr : c.nr = 0) (result : c.result = some n) (read : SinkRead e c q n id bytes)
    (status : q.pipes[2]? = some id) (unread : q.marker = none) (small : bytes.size ≤ 1) :
    Outcome h e i (fun x => {x with marker := some bytes}) none false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% modifyAttempt) (monAt installed h) fun x => {x with marker := some bytes} := by
    obtain ⟨⟨f, file, pipe⟩, nonneg, waitedSome, count, copied⟩ := read
    obtain ⟨st, waited⟩ := Option.isSome_iff_exists.mp waitedSome
    have count' : ¬ c.args.arg3 = 0#64 := count
    have notIntr : (n == -4) = false := by
      rw [beq_eq_false_iff_ne]; intro bad; rw [bad] at nonneg; exact absurd nonneg (by decide)
    rw [obsFn% requestStep.eq_def]
    simp [nr, file, pipe, notIntr, Int.not_lt.mpr nonneg, waited, count', copied, status, unread,
      small]
  unfold Outcome
  rw [monAt_request s (read_checks nr read) result, step]
  exact modify_shape _ s.step.active.1

/-- An output read: the bytes extend the attempt's output. -/
theorem output_read_outcome {id : PipeId} {bytes marker : ByteArray} (s : Silent h e c i q)
    (nr : c.nr = 0) (result : c.result = some n) (read : SinkRead e c q n id bytes)
    (output : q.pipes[1]? = some id) (open_ : q.drained = false) (marked : q.marker = some marker)
    (positive : 0 < n) :
    Outcome h e i (fun x => {x with output := x.output ++ bytes}) none false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% modifyAttempt) (monAt installed h) fun x => {x with output := x.output ++ bytes} := by
    obtain ⟨⟨f, file, pipe⟩, nonneg, waitedSome, count, copied⟩ := read
    obtain ⟨st, waited⟩ := Option.isSome_iff_exists.mp waitedSome
    have count' : ¬ c.args.arg3 = 0#64 := count
    have notIntr : (n == -4) = false := by
      rw [beq_eq_false_iff_ne]; intro bad; rw [bad] at nonneg; exact absurd nonneg (by decide)
    rw [obsFn% requestStep.eq_def]
    simp [nr, file, pipe, notIntr, Int.not_lt.mpr nonneg, waited, count', copied, output, open_,
      marked, positive]
  unfold Outcome
  rw [monAt_request s (read_checks nr read) result, step]
  exact modify_shape _ s.step.active.1

/-- The end of the output after the kill: the attempt is drained and the session takes the
engine's result. -/
theorem eof_read_outcome {id : PipeId} {bytes marker : ByteArray} {k : Int} {status : UInt32}
    (s : Silent h e c i q) (nr : c.nr = 0) (result : c.result = some n)
    (read : SinkRead e c q n id bytes) (output : q.pipes[1]? = some id) (open_ : q.drained = false)
    (marked : q.marker = some marker) (zero : n = 0) (killed : q.kill = some k)
    (code : k = 0 ∨ k = -3) (waited : q.waited = some status) :
    Outcome h e i (fun x => {x with drained := true})
      (some (.engine status marker[0]? q.output)) false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% feed) ((obsFn% modifyAttempt) (monAt installed h) fun x => {x with drained := true})
        (.engine status marker[0]? q.output) := by
    obtain ⟨⟨f, file, pipe⟩, nonneg, _, count, copied⟩ := read
    have count' : ¬ c.args.arg3 = 0#64 := count
    have codeOk : (k != 0 && k != -3) = false := by
      rcases code with rfl | rfl <;> decide
    subst zero
    rw [obsFn% requestStep.eq_def]
    simp [nr, file, pipe, waited, count', copied, output, open_, marked, killed, codeOk]
  unfold Outcome
  rw [monAt_request s (read_checks nr read) result, step]
  exact modify_feed_shape _ s.step.active.1 (by intro _ sent; cases sent)

/-- An interrupted read of a pipe changes nothing; PID 1 reads again. -/
theorem read_interrupted_outcome {id : PipeId} {g : OpenFile} (s : Silent h e c i q)
    (nr : c.nr = 0) (result : c.result = some n) (file : e.callFile c = some g)
    (pipe : g.target = .pipe id) (interrupted : n = -4) : Outcome h e i _root_.id none false := by
  have checks : Checks (monAt installed h) e c q := by
    refine ⟨by simp [nr, launchNumbers], fun _ g' found => ⟨id, ?_⟩, by simp [nr], by simp [nr],
      by simp [nr]⟩
    rw [file] at found; cases found; exact pipe
  have step : (obsFn% requestStep) (monAt installed h) q e c n = monAt installed h := by
    rw [obsFn% requestStep.eq_def]
    simp [nr, file, pipe, interrupted]
  unfold Outcome
  rw [monAt_request s checks result, step]
  exact keep_shape _ _

/-- A failed read of a pipe is fatal. -/
theorem read_failed_outcome {id : PipeId} {g : OpenFile} (s : Silent h e c i q)
    (nr : c.nr = 0) (result : c.result = some n) (file : e.callFile c = some g)
    (pipe : g.target = .pipe id) (failed : n < 0) (other : n ≠ -4) :
    Outcome h e i _root_.id (some .fatal) false := by
  have checks : Checks (monAt installed h) e c q := by
    refine ⟨by simp [nr, launchNumbers], fun _ g' found => ⟨id, ?_⟩, by simp [nr], by simp [nr],
      by simp [nr]⟩
    rw [file] at found; cases found; exact pipe
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% feed) (monAt installed h) .fatal := by
    rw [obsFn% requestStep.eq_def]
    simp [nr, file, pipe, other, failed]
  unfold Outcome
  rw [monAt_request s checks result, step]
  exact feed_shape s.step.active.1 (by intro _ sent; cases sent)

/-! ### `close` after the clock sample -/

/-- A `close` after the clock sample leaves the monitor as it was, or, if it fails on one of the
attempt's pipe ends while the child runs unkilled before the deadline, makes the cleanup
necessary and is fatal. -/
theorem close_sampled_outcome (s : Silent h e c i q) (nr : c.nr = 3) (result : c.result = some n)
    (sampled : q.t.isSome = true) :
    Outcome h e i _root_.id none false ∨
      Outcome h e i (fun x => {x with cleanupNeeded := true}) (some .fatal) false := by
  have time : q.t.isNone = false := by cases t : q.t <;> simp [t] at sampled ⊢
  have step : (obsFn% requestStep) (monAt installed h) q e c n = monAt installed h ∨
      (obsFn% requestStep) (monAt installed h) q e c n =
        (obsFn% feed) ((obsFn% modifyAttempt) (monAt installed h)
          fun x => {x with cleanupNeeded := true}) .fatal := by
    rw [obsFn% requestStep.eq_def]
    simp only [nr, Id.run, pure, time, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr rfl
  unfold Outcome
  rw [monAt_request s (checks_of_number (by simp [nr])) result]
  rcases step with keep | cleanup
  · left; rw [keep]; exact keep_shape _ _
  · right; rw [cleanup]; exact modify_feed_shape _ s.step.active.1 (by intro _ sent; cases sent)

/-- Without a child the sampled `close` leaves the monitor as it was. -/
theorem close_childless_outcome (s : Silent h e c i q) (nr : c.nr = 3)
    (result : c.result = some n) (sampled : q.t.isSome = true) (childless : q.child = none) :
    Outcome h e i _root_.id none false := by
  have time : q.t.isNone = false := by cases t : q.t <;> simp [t] at sampled ⊢
  have step : (obsFn% requestStep) (monAt installed h) q e c n = monAt installed h := by
    rw [obsFn% requestStep.eq_def]
    simp [nr, time, childless]
  unfold Outcome
  rw [monAt_request s (checks_of_number (by simp [nr])) result, step]
  exact keep_shape _ _

/-! ### The input `write` and `close` before the clock sample -/

/-- The input pipe's write end, under an attempt without a clock sample or child. -/
structure InputEnd (e : Edge) (c : Call) (q : Attempt) (id : PipeId) (g : OpenFile) : Prop where
  file : e.callFile c = some g
  pipe : g.target = .pipe id
  first : q.pipes[0]? = some id
  writable : g.Writable
  unsampled : q.t = none
  childless : q.child = none

private theorem input_checks {a : Monitor} {id : PipeId} {g : OpenFile} (nr : c.nr = 1 ∨ c.nr = 3)
    (input : InputEnd e c q id g) : Checks a e c q := by
  refine ⟨by rcases nr with nr | nr <;> simp [nr, launchNumbers], fun z => ?_, fun _ g' found => ?_,
    fun k => ?_, fun k => ?_⟩
  · rcases nr with nr | nr <;> simp [nr] at z
  · rw [input.file] at found; cases found
    exact ⟨id, input.pipe, input.first, input.unsampled⟩
  · rcases nr with nr | nr <;> simp [nr] at k
  · rcases nr with nr | nr <;> simp [nr] at k

/-- A failed input `write` or `close`, or a `write` that returns zero for a positive count, marks
the setup as failed. -/
theorem input_failed_outcome {id : PipeId} {g : OpenFile} (s : Silent h e c i q)
    (nr : c.nr = 1 ∨ c.nr = 3) (result : c.result = some n) (input : InputEnd e c q id g)
    (failed : (n < 0 ∧ n ≠ -4) ∨ (c.nr = 1 ∧ n = 0 ∧ c.args.arg3 ≠ 0)) :
    Outcome h e i (fun x => {x with setupFailed := true}) none false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% modifyAttempt) (monAt installed h) fun x => {x with setupFailed := true} := by
    have test : ((n < 0 && n != -4) || (c.nr == 1 && n == 0 && c.args.arg3 != 0)) = true := by
      rcases failed with ⟨neg, ne⟩ | ⟨one, zero, count⟩ <;> simp_all
    rw [obsFn% requestStep.eq_def]
    rcases nr with nr | nr <;> rw [nr] at test ⊢ <;>
      simp [input.childless, input.unsampled, input.file, input.pipe, input.first,
        decide_eq_true input.writable] <;> simp_all
  unfold Outcome
  rw [monAt_request s (input_checks nr input) result, step]
  exact modify_shape _ s.step.active.1

/-- The input `close` that removes the pipe's last writer marks the input closed. -/
theorem input_closed_outcome {id : PipeId} {g : OpenFile} (s : Silent h e c i q)
    (nr : c.nr = 3) (result : c.result = some n) (input : InputEnd e c q id g) (zero : n = 0)
    (fresh : q.inputClosed = false) (writer : e.before.external.pipeHasWriter id = true)
    (last : e.after.external.pipeHasWriter id = false) :
    Outcome h e i (fun x => {x with inputClosed := true}) none false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n =
      (obsFn% modifyAttempt) (monAt installed h) fun x => {x with inputClosed := true} := by
    subst zero
    rw [obsFn% requestStep.eq_def]
    simp [nr, input.childless, input.unsampled, input.file, input.pipe, input.first,
      decide_eq_true input.writable, fresh, writer, last]
  unfold Outcome
  rw [monAt_request s (input_checks (.inr nr) input) result, step]
  exact modify_shape _ s.step.active.1

/-- Any other completed input `write` (a partial or full write, or an interrupted one) leaves the
monitor as it was. -/
theorem input_written_outcome {id : PipeId} {g : OpenFile} (s : Silent h e c i q)
    (nr : c.nr = 1) (result : c.result = some n) (input : InputEnd e c q id g)
    (written : 0 < n ∨ n = -4 ∨ (n = 0 ∧ c.args.arg3 = 0)) : Outcome h e i _root_.id none false := by
  have step : (obsFn% requestStep) (monAt installed h) q e c n = monAt installed h := by
    rw [obsFn% requestStep.eq_def]
    rcases written with pos | intr | ⟨zero, count⟩
    · have nn : ¬ n < 0 := Int.not_lt.mpr (Int.le_of_lt pos)
      have nz : n ≠ 0 := Int.ne_of_gt pos
      simp [nr, input.childless, input.unsampled, input.file, input.pipe, input.first,
        decide_eq_true input.writable, nn, nz]
    · subst intr
      simp [nr, input.childless, input.unsampled, input.file, input.pipe, input.first,
        decide_eq_true input.writable]
    · subst zero
      simp [nr, input.childless, input.unsampled, input.file, input.pipe, input.first,
        decide_eq_true input.writable, count]
  unfold Outcome
  rw [monAt_request s (input_checks (.inl nr) input) result, step]
  exact keep_shape _ _

end Arms

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
