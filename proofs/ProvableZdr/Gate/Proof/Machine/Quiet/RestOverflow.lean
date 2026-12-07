import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Attempt.Derive
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls
import ProvableZdr.Gate.Proof.Machine.Quiet.RestCalls
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The overflow clauses of a quiet edge

A quiet edge (`NoEmission`) keeps the monitor up to its position. After an earlier deadline
overflow the active attempt has no child, a sampled clock and a terminal session phase
(`OverflowCleanup`). The monitor would change on each of the following edges, so none of them is
quiet:

* a call of a task other than PID 1 (the monitor rejects a caller that is not the attempt's
  child);
* a returning `fork` or `pipe2` of PID 1 (the monitor rejects them outside the forking and the
  starting phase);
* a returning truncating `open` of PID 1, unless a truncation was already attempted;
* a returning `clock_gettime(1)` with result 0 under an active attempt (it sets the attempt's
  clock sample, which the starting phase has empty).

`fork` always returns (`fork_reply_returns_user`), so the fork clause needs no residue. PID 1's
descriptor table is kept by a run, a schedule and a network event (`Pid1FdsEq`). Across a reply or
a resume PID 1 stays free of pipes by the frame at the source history and the
handler effects of PID 1's own `open`, `close`, `socket` and `pipe2` (`replies_of_history`). -/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Contracts.Attempt

expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep as request_step_eq
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed as feed_eq
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt as modify_attempt_eq

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt

/-! ## The monitor's helpers -/

/-- The monitor after one more edge. -/
theorem monAt_snoc (h : List Edge) (e : Edge) :
    monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
  simp [monAt, monitor, List.foldl_append]

theorem modifyAttempt_active {a : Monitor} {i : Nat} (f : Attempt → Attempt)
    (active : a.active = some i) :
    ModifyAttempt a f = {a with attempts := a.attempts.modify i f} := by
  rw [modify_attempt_eq, active]

theorem modifyAttempt_truncate (a : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt a f).truncateAttempted = a.truncateAttempted := by
  rw [modify_attempt_eq]
  split <;> rfl

theorem feed_truncate (a : Monitor) (input : Input) :
    (Feed a input).truncateAttempted = a.truncateAttempted := by
  rw [feed_eq]
  simp only [Id.run, pure]
  repeat' split
  all_goals first | rfl | exact modifyAttempt_truncate _ _

/-- With an attempt active and outside a send, an input only steps the session. -/
theorem feed_active {a : Monitor} {i : Nat} {input : Input} (active : a.active = some i)
    (phase : ∀ f next, a.session.phase ≠ .sending f next) :
    Feed a input = {a with session := step a.session input} := by
  rw [feed_eq]
  simp only [Id.run, pure, active, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- Under an active attempt and outside a send, a fed update of the attempt is that update. -/
theorem feed_modify_attempts {a : Monitor} {i : Nat} {q : Attempt} (f : Attempt → Attempt)
    (input : Input) (active : a.active = some i) (attempt : a.attempts[i]? = some q)
    (phase : ∀ g next, a.session.phase ≠ .sending g next) :
    (Feed (ModifyAttempt a f) input).attempts[i]? = some (f q) := by
  rw [modifyAttempt_active f active,
    feed_active (a := {a with attempts := a.attempts.modify i f}) (i := i) active phase]
  simp [Array.getElem?_modify, attempt]

/-- The fields a quiet edge keeps in the monitor. -/
structure Kept (a b : Monitor) : Prop where
  valid : b.valid = a.valid
  session : b.session = a.session
  active : b.active = a.active
  attempts : b.attempts = a.attempts
  truncate : b.truncateAttempted = a.truncateAttempted

theorem kept_of_quiet {h s d u es} (quiet : NoEmission h s d u es) :
    Kept (monAt installed h) (observe installed (monAt installed h) ⟨s,d,u,es⟩) := by
  have eq := quiet.2.2.2.2
  rw [monAt_snoc] at eq
  exact ⟨(congrArg Monitor.valid eq :), (congrArg Monitor.session eq :),
    (congrArg Monitor.active eq :), (congrArg Monitor.attempts eq :),
    (congrArg Monitor.truncateAttempted eq :)⟩

/-! ## Calls that change the monitor -/

/-- A call of another task under an attempt without a child invalidates the monitor. -/
theorem stranger_invalid {a : Monitor} {e : Edge} {c : Call} {i : Nat} {q : Attempt}
    (out : e.events.filterMap installed.vsock.output = [])
    (ns : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (who : c.tid ≠ pid1)
    (active : a.active = some i) (attempt : a.attempts[i]? = some q) (child : q.child = none) :
    (observe installed a e).valid = false := by
  simp [observe, call, who, out, ns, active, attempt, child, Id.run, bind, pure, forIn]

/-- In a terminal phase the monitor rejects a returning `fork` or `pipe2` of PID 1: the first
belongs to the forking phase and the second to the starting phase. -/
theorem launch_invalid {a : Monitor} {e : Edge} {c : Call} {i : Nat} {q : Attempt} {n : Int}
    (out : e.events.filterMap installed.vsock.output = [])
    (ns : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 57 ∨ c.nr = 293)
    (res : c.result = some n)
    (active : a.active = some i) (attempt : a.attempts[i]? = some q)
    (phase : match a.session.phase with | .truncating | .retryTruncate | .paused => True | _ => False) :
    (observe installed a e).valid = false := by
  cases ph : a.session.phase <;> simp only [ph] at phase
  all_goals
    rcases nr with nr | nr <;>
    simp [observe, call, who, nr, res, out, ns, active, attempt, ph, Id.run, bind, pure, forIn,
      request_step_eq]

/-- A returning truncating `open` of PID 1 leaves the monitor with a truncation attempted. -/
theorem open_attempted {a : Monitor} {e : Edge} {c : Call} {n : Int}
    (out : e.events.filterMap installed.vsock.output = [])
    (ns : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 2)
    (flags : c.args.arg2 = 0x80201) (res : c.result = some n)
    (valid : (observe installed a e).valid = true) :
    (observe installed a e).truncateAttempted = true := by
  revert valid
  simp [observe, call, who, nr, flags, res, out, ns, Id.run, bind, pure, forIn]
  split
  · simp
  · intro _
    rw [feed_truncate]

/-- A returning `clock_gettime(1)` with result 0 under an active attempt samples the attempt's
clock. -/
theorem clock_sampled {a : Monitor} {e : Edge} {c : Call} {i : Nat} {q : Attempt} {t : Nat}
    (out : e.events.filterMap installed.vsock.output = [])
    (ns : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 228) (clock : c.args.arg1 = 1)
    (res : c.result = some 0) (time : timespec e.after c.args.arg2 = some t)
    (active : a.active = some i) (attempt : a.attempts[i]? = some q)
    (valid : (observe installed a e).valid = true) :
    (∃ keys j, a.session.phase = .starting keys j) ∧
      ∃ q', (observe installed a e).attempts[i]? = some q' ∧ q'.t = some t := by
  revert valid
  cases ph : a.session.phase
  case starting keys j =>
    simp [observe, call, who, nr, clock, res, time, out, ns, active, attempt, ph, Id.run, bind,
      pure, forIn, request_step_eq]
    split
    · simp
    · intro _
      exact ⟨_, feed_modify_attempts _ _ active attempt (fun g next => by simp [ph]), rfl⟩
  all_goals
    simp [observe, call, who, nr, res, out, ns, active, attempt, ph, Id.run, bind,
      pure, forIn, request_step_eq]

/-- With no attempt the monitor rejects a `fork` of PID 1. -/
theorem fork_unattended {a : Monitor} {e : Edge} {c : Call}
    (out : e.events.filterMap installed.vsock.output = [])
    (ns : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (idle : a.active.bind (a.attempts[·]?) = none) : (observe installed a e).valid = false := by
  cases act : a.active with
  | none => simp [observe, call, who, nr, out, ns, act, Id.run, bind, pure, forIn]
  | some i =>
    have att : a.attempts[i]? = none := by simpa [act] using idle
    simp [observe, call, who, nr, out, ns, act, att, Id.run, bind, pure, forIn]

/-- A returning positive `fork` of PID 1 under an attempt is rejected, or the attempt had no
child and the monitor records one. -/
theorem fork_recorded {a : Monitor} {e : Edge} {c : Call} {i : Nat} {q : Attempt} {n : Int}
    (out : e.events.filterMap installed.vsock.output = [])
    (ns : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (res : c.result = some n) (pos : 0 < n)
    (active : a.active = some i) (attempt : a.attempts[i]? = some q)
    (valid : (observe installed a e).valid = true) :
    q.child = none ∧
      ∃ q', (observe installed a e).attempts[i]? = some q' ∧ q'.child = some ⟨n.toNat⟩ := by
  revert valid
  cases ph : a.session.phase
  case forking =>
    simp [observe, call, who, nr, res, out, ns, active, attempt, ph, Id.run, bind, pure, forIn,
      request_step_eq]
    split
    · simp
    · rename_i ok
      intro _
      refine ⟨?_, _, feed_modify_attempts _ _ active attempt (fun g next => by simp [ph]), ?_⟩
      · have parts : (¬n = 0 ∧ ¬q.t = none) ∧ q.child = none := by simpa using ok
        exact parts.2
      · simp
  all_goals
    simp [observe, call, who, nr, res, out, ns, active, attempt, ph, Id.run, bind, pure, forIn,
      request_step_eq]

/-! ## The clauses on one quiet edge -/

/-- A quiet edge under an active attempt is not a deadline overflow: the monitor would sample the
attempt's clock, which the starting phase has empty. -/
theorem not_overflow_of_active {h s w d u es} {i : Nat} {q : Attempt}
    (inv : Invariant installed h s w) (quiet : NoEmission h s d u es)
    (active : (monAt installed h).active = some i)
    (attempt : (monAt installed h).attempts[i]? = some q) : ¬ DeadlineOverflow ⟨s,d,u,es⟩ := by
  rintro ⟨c, t, call, who, nr, clock, res, time, _⟩
  have kept := kept_of_quiet quiet
  have valid := kept.valid.trans inv.endpoint.monitor
  obtain ⟨⟨keys, j, ph⟩, q', at', sampled⟩ :=
    clock_sampled quiet.1 quiet.2.1 call who nr clock res time active attempt valid
  obtain ⟨act, q0, at0, _, _, empty, _⟩ :=
    (Launch.monAt_monInv installed h inv.endpoint.monitor).starting keys j ph
  obtain rfl : i = j := Option.some.inj (active.symm.trans act)
  obtain rfl : q = q0 := Option.some.inj (attempt.symm.trans at0)
  rw [kept.attempts, attempt] at at'
  obtain rfl := Option.some.inj at'
  rw [empty] at sampled
  cases sampled

/-- A quiet edge is a deadline overflow only with no active attempt. -/
theorem not_overflow_of_quiet {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es)
    (fresh : (monAt installed h).active.bind ((monAt installed h).attempts[·]?) = none →
      ¬ DeadlineOverflow ⟨s,d,u,es⟩) : ¬ DeadlineOverflow ⟨s,d,u,es⟩ := by
  cases active : (monAt installed h).active with
  | none => exact fresh (by rw [active]; rfl)
  | some i =>
    cases attempt : (monAt installed h).attempts[i]? with
    | none => exact fresh (by rw [active]; exact attempt)
    | some q => exact not_overflow_of_active inv quiet active attempt

/-- After an overflow no quiet edge is a `fork`: a caller other than PID 1 is not the attempt's
child, PID 1's `fork` returns to user mode, and no blocked call of PID 1 is a `fork`. -/
theorem no_fork {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (seen : OverflowSeen h) : ∀ c, (Edge.mk s d u es).call = some c → c.nr ≠ 57 := by
  intro c call nr
  obtain ⟨phase, ⟨i, q, t, active, attempt, _, _, child, _⟩, _⟩ := inv.endpoint.overflow seen
  have kept := kept_of_quiet quiet
  have valid := kept.valid.trans inv.endpoint.monitor
  by_cases who : c.tid = pid1
  · have returned : ∃ n, c.result = some n := by
      obtain ⟨tid, cnr, args, cres⟩ := c
      change tid = pid1 at who
      subst who
      change cnr = 57 at nr
      subst nr
      rcases call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
      · change d = .reply a at dec
        subst dec
        obtain ⟨ref, pending, number, _, result⟩ := call_reply rfl call
        have fork : Engine.syscallNumber ref.entry.context = 57 :=
          BitVec.eq_of_toNat_eq number.symm
        obtain ⟨v, _, _, live, _⟩ := fork_reply_returns_user inv pending fork step
        obtain ⟨task, found, user⟩ := Option.map_eq_some_iff.mp live
        change cres = _ at result
        rw [result]
        change ∃ n, Option.map BitVec.toInt (callValue u pid1) = some n
        simp [callValue, found, user]
      · change d = .resume pid1 a at dec
        obtain ⟨_, task, entry, wait, found, blocked, number, _⟩ := call_resume dec call
        exact (mi.pid1Ctx.blocked_number found blocked number.symm).elim
    obtain ⟨n, res⟩ := returned
    have bad := launch_invalid quiet.1 quiet.2.1 call who (.inl nr) res active attempt phase
    rw [valid] at bad
    cases bad
  · have bad := stranger_invalid quiet.1 quiet.2.1 call who active attempt child
    rw [valid] at bad
    cases bad

/-- No quiet edge is a returning positive `fork` of PID 1: the monitor would reject it or record
its child. -/
theorem no_positive_fork {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) {c : Call} {n : Int}
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (res : c.result = some n) (pos : 0 < n) : False := by
  have kept := kept_of_quiet quiet
  have valid := kept.valid.trans inv.endpoint.monitor
  cases active : (monAt installed h).active with
  | none =>
    have bad := fork_unattended quiet.1 quiet.2.1 call who nr (by rw [active]; rfl)
    rw [valid] at bad
    cases bad
  | some i =>
    cases attempt : (monAt installed h).attempts[i]? with
    | none =>
      have bad := fork_unattended quiet.1 quiet.2.1 call who nr (by rw [active]; exact attempt)
      rw [valid] at bad
      cases bad
    | some q =>
      obtain ⟨empty, q', at', recorded⟩ :=
        fork_recorded quiet.1 quiet.2.1 call who nr res pos active attempt valid
      rw [kept.attempts, attempt] at at'
      obtain rfl := Option.some.inj at'
      rw [empty] at recorded
      cases recorded

/-- After an overflow a quiet returning truncating `open` finds a truncation already attempted,
so PID 1 holds no pipe. -/
theorem pipes_of_returned {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) (seen : OverflowSeen h) :
    ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 2 → c.args.arg2 = 0x80201 →
      c.result ≠ none → NoGatePipes s := by
  intro c call who nr flags returned
  obtain ⟨n, res⟩ := Option.ne_none_iff_exists'.mp returned
  have kept := kept_of_quiet quiet
  have valid := kept.valid.trans inv.endpoint.monitor
  have tried := open_attempted quiet.1 quiet.2.1 call who nr flags res valid
  exact (inv.endpoint.overflow seen).2.2 (.inr (kept.truncate.symm.trans tried))

/-- A reply to PID 1's `open` returns to user mode (`open_handler`, `reply_returned`), so an `open`
of PID 1 that the edge reports with no result was blocked and is completed by a resume. -/
theorem open_unreturned {s d u es} (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) {c : Call}
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 2)
    (unreturned : c.result = none) : ∃ a, d = .resume pid1 a := by
  obtain ⟨tid, cnr, args, cres⟩ := c
  change tid = pid1 at who
  subst who
  change cnr = 2 at nr
  subst nr
  rcases call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
  · change d = .reply a at dec
    subst dec
    exfalso
    obtain ⟨ref, pending, number, _, _⟩ := call_reply rfl call
    obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup ref
    rcases Coverage.reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨t, current, branches⟩
    · rw [idle] at cur
      cases cur
    · obtain rfl : pid1 = t := Option.some.inj (cur.symm.trans current)
      rcases branches with ⟨call', r, pending', ran, done⟩ | ⟨task, work, r, f0, ph0, _, _⟩ |
        ⟨task, _, f0, ph0, _, _⟩ | ⟨task, ctx0, addr0, result0, f0, ph0, _, _⟩
      · obtain rfl : ref = call' := Option.some.inj (pending.symm.trans pending')
        have opened : Engine.syscallNumber ref.entry.context = 2 :=
          BitVec.eq_of_toNat_eq number.symm
        rw [opened] at ran
        obtain ⟨v, out⟩ := open_outcome ran
        exact reply_returned mi ref out (open_handler cur ran).1 done call unreturned
      · obtain rfl := Option.some.inj (f0.symm.trans found)
        rw [ph0] at phase
        cases phase
      · obtain rfl := Option.some.inj (f0.symm.trans found)
        rw [ph0] at phase
        cases phase
      · obtain rfl := Option.some.inj (f0.symm.trans found)
        rw [ph0] at phase
        cases phase
  · exact ⟨a, dec⟩

/-- PID 1's `open` returns a value: a reply to it returns to user (`open_unreturned`), and PID 1 is
never blocked in an `open` (`Extra.KernelStop.pid1_open_not_blocked`), so no resume completes
one. -/
theorem open_returned {s d u es} (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (unblocked : ∀ t entry wait, s.external.task? pid1 = some t → t.phase = .blocked entry wait →
      (Engine.syscallNumber entry.context).toNat ≠ 2)
    {c : Call} (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 2) :
    c.result ≠ none := by
  intro unreturned
  obtain ⟨a, rfl⟩ := open_unreturned mi step call who nr unreturned
  obtain ⟨_, task, entry, wait, found, phase, number, _, _⟩ := call_resume rfl call
  exact unblocked task entry wait found phase (number.symm.trans nr)

/-- After an overflow every call of a quiet edge is PID 1's, and it is not a returning `pipe2`. -/
theorem calls_after_overflow {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) (seen : OverflowSeen h) :
    ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 ∧ (c.nr = 293 → c.result = none) := by
  intro c call
  obtain ⟨phase, ⟨i, q, t, active, attempt, _, _, child, _⟩, _⟩ := inv.endpoint.overflow seen
  have kept := kept_of_quiet quiet
  have valid := kept.valid.trans inv.endpoint.monitor
  have who : c.tid = pid1 := by
    apply Classical.byContradiction
    intro other
    have bad := stranger_invalid quiet.1 quiet.2.1 call other active attempt child
    rw [valid] at bad
    cases bad
  refine ⟨who, fun nr => ?_⟩
  cases res : c.result with
  | none => rfl
  | some n =>
    have bad := launch_invalid quiet.1 quiet.2.1 call who (.inr nr) res active attempt phase
    rw [valid] at bad
    cases bad

/-! ## PID 1's descriptors -/

/-- PID 1 stays free of pipes across a step that keeps its descriptor table. -/
theorem noGatePipes_of_table {s u : KernelState} {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    (eq : ForkHistory.Pid1FdsEq s.external u.external) (empty : NoGatePipes s) : NoGatePipes u := by
  intro fd f' held pipe target
  obtain ⟨f, old, _, kept⟩ := eq.descriptor_back hinit htbl held
  rcases kept with same | ⟨a, b, late, _⟩ | ⟨a, b, late, _⟩ | ⟨a, b, late, _⟩
  · exact empty fd f old pipe (same.symm.trans target)
  all_goals
    rw [target] at late
    cases late

/-- The same outside a set of slots, none of which holds a pipe end afterwards. -/
theorem noGatePipes_of_except {S : Nat → Prop} {s u : KernelState} {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    (exc : ForkHistory.Pid1FdsEqExcept S s.external u.external)
    (changed : ∀ n, S n → ∀ f, descriptorFile? u pid1 n = some f → ∀ pipe, f.target ≠ .pipe pipe)
    (empty : NoGatePipes s) : NoGatePipes u := by
  intro fd f' held pipe target
  by_cases hS : S fd
  · exact changed fd hS f' held pipe target
  · obtain ⟨f, old, _, kept⟩ := exc.descriptor_back hinit htbl hS held
    rcases kept with same | ⟨a, b, late, _⟩ | ⟨a, b, late, _⟩ | ⟨a, b, late, _⟩
    · exact empty fd f old pipe (same.symm.trans target)
    all_goals
      rw [target] at late
      cases late

/-- PID 1 stays free of pipes across a step from a machine state that keeps its descriptor
table. -/
theorem noGatePipes_of_fdsEq {s u : KernelState} (mi : MachineInv s)
    (eq : ForkHistory.Pid1FdsEq s.external u.external) (empty : NoGatePipes s) : NoGatePipes u := by
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨_, _, ⟨tbl, tableOf⟩, _⟩ :=
    KernelFrame.task_resources facts.tasks initFound (by simp [Task.holdsResources, initAlive])
  exact noGatePipes_of_table initFound tableOf eq empty

/-- An accepted decision other than a reply or a resume keeps PID 1 free of pipes. -/
theorem noGatePipes_step {s d u es} (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (kind : ¬((∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a)) (empty : NoGatePipes s) :
    NoGatePipes u := by
  obtain ⟨_, facts⟩ := mi.procs
  cases d with
  | run inputs =>
    exact noGatePipes_of_fdsEq mi (ForkHistory.Pid1FdsEq.TablesOpenEq.run mi step).toPid1FdsEq empty
  | schedule tid =>
    exact noGatePipes_of_fdsEq mi (ForkHistory.Pid1FdsEq.TablesOpenEq.schedule
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).toPid1FdsEq empty
  | network id event =>
    exact noGatePipes_of_fdsEq mi (ForkHistory.Pid1FdsEq.pid1FdsEq_network step) empty
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | reply answers => exact (kind (.inl ⟨answers, rfl⟩)).elim
  | resume tid answers => exact (kind (.inr ⟨tid, answers, rfl⟩)).elim

/-- A reply or a resume keeps PID 1 free of pipes when every call of the edge is PID 1's and no
`pipe2` returns (what the monitor gives after an overflow, `calls_after_overflow`). A reply or a
resume that completes none of PID 1's descriptor calls keeps PID 1's table: `KernelFrame.pid1Fds_frame_at` on its source archive. Of PID 1's own descriptor calls, `open` installs a file or a driver object
(`open_handler`), `close` frees a slot, `socket` installs a socket, and a `pipe2` that installs
its two ends returns to user mode (`reply_returned`), which the premise excludes. -/
theorem replies_of_history {h s w d u es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (step : Engine.step P s d = .next u es)
    (kind : (∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a)
    (calls : ∀ c, (Edge.mk s d u es).call = some c →
      c.tid = pid1 ∧ (c.nr = 293 → c.result = none))
    (empty : NoGatePipes s) : NoGatePipes u := by
  cases completed : Sub.Pid1OpenSites.fdReply ⟨s,d,u,es⟩ with
  | none =>
    exact noGatePipes_of_fdsEq mi (KernelFrame.pid1Fds_frame_at inv mi
      (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv machines) step kind
      (Sub.Pid1OpenSites.noPid1FdCompletion_of_fdReply (e := ⟨s,d,u,es⟩) mi completed)) empty
  | some got =>
    cases d with
    | reply answers =>
      simp only [Sub.Pid1OpenSites.fdReply] at completed
      split at completed
      · rename_i cur
        obtain ⟨call, pending, listed⟩ := Option.bind_eq_some_iff.mp completed
        split at listed
        · rename_i member
          clear listed completed
          obtain ⟨_, facts⟩ := mi.procs
          obtain ⟨init, hinit, _, initAlive, _⟩ := mi.pid1.pid1Process.task
          obtain ⟨_, _, ⟨tbl, htbl⟩, _⟩ :=
            KernelFrame.task_resources facts.tasks hinit (by simp [Task.holdsResources, initAlive])
          have noRes := (Sub.Pid1Table.ledgerAgrees_of_history inv machines).noReserved
          have noKvm := inv.endpoint.noKvm
          obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
          rcases Coverage.reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨t, current, branches⟩
          · rw [cur] at idle
            cases idle
          · obtain rfl : pid1 = t := Option.some.inj (cur.symm.trans current)
            rcases branches with ⟨call', r, pending', ran, done⟩ | ⟨task, work, r, f0, ph0, _, _⟩ |
              ⟨task, _, f0, ph0, _, _⟩ | ⟨task, ctx0, addr0, result0, f0, ph0, _, _⟩
            · obtain rfl : call = call' := Option.some.inj (pending.symm.trans pending')
              obtain ⟨handled, _⟩ := ChildCases.handlerKept inv mi pending ran
              have fin : ForkHistory.Pid1FdsEq r.kernel u.external :=
                (ForkHistory.Pid1FdsEq.TablesOpenEq.completeSyscall handled.2.1 handled.2.2
                  done).toPid1FdsEq
              suffices mid : (∃ init' tbl', r.kernel.task? pid1 = some init' ∧
                  r.kernel.fileTable? init'.fileTable = some tbl') ∧
                  NoGatePipes {s with external := r.kernel} by
                obtain ⟨⟨init', tbl', hinit', htbl'⟩, free⟩ := mid
                exact noGatePipes_of_table (s := {s with external := r.kernel}) hinit' htbl' fin
                  free
              have table {S : Nat → Prop}
                  (exc : ForkHistory.Pid1FdsEqExcept S s.external r.kernel) :
                  ∃ init' tbl', r.kernel.task? pid1 = some init' ∧
                    r.kernel.fileTable? init'.fileTable = some tbl' := by
                obtain ⟨init', hinit', hft', _⟩ := exc.task init hinit
                obtain ⟨tbl', htbl', _, _⟩ := exc.table init tbl hinit htbl
                exact ⟨init', tbl', hinit', hft'.symm ▸ htbl'⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with nr | nr | nr | nr
              · have number : Engine.syscallNumber call.entry.context = 2 :=
                  BitVec.eq_of_toNat_eq nr
                rw [number] at ran
                obtain ⟨v, _, _, failed | ⟨fd, f, _, _, _, exc⟩⟩ :=
                  ForkHistory.pid1_open_execute cur noKvm noRes ran
                · exact ⟨table (.of_fdsEq (S := fun _ => False) failed.2.2),
                    (open_handler cur ran).2 empty⟩
                · exact ⟨table exc, (open_handler cur ran).2 empty⟩
              · have number : Engine.syscallNumber call.entry.context = 3 :=
                  BitVec.eq_of_toNat_eq nr
                rw [number] at ran
                obtain ⟨v, _, _, _, _, ⟨_, same, _⟩ | ⟨_, freed, exc, _⟩⟩ :=
                  ForkHistory.pid1_close_execute cur noKvm mi.sockets noRes ran
                · exact ⟨table (.of_fdsEq (S := fun _ => False) same),
                    noGatePipes_of_table (u := {s with external := r.kernel}) hinit htbl same
                      empty⟩
                · refine ⟨table exc, noGatePipes_of_except (u := {s with external := r.kernel})
                    hinit htbl exc ?_ empty⟩
                  intro n at_ f held
                  rw [at_, Sub.Pid1OpenSites.free_descriptor_none freed] at held
                  cases held
              · have number : Engine.syscallNumber call.entry.context = 41 :=
                  BitVec.eq_of_toNat_eq nr
                rw [number] at ran
                obtain ⟨v, _, _, _, ⟨_, _, same⟩ | ⟨fd, id, status, _, _, installed, exc⟩⟩ :=
                  ForkHistory.pid1_socket_execute cur noKvm noRes ran
                · exact ⟨table (.of_fdsEq (S := fun _ => False) same),
                    noGatePipes_of_table (u := {s with external := r.kernel}) hinit htbl same
                      empty⟩
                · refine ⟨table exc, noGatePipes_of_except (u := {s with external := r.kernel})
                    hinit htbl exc ?_ empty⟩
                  intro n at_ f held pipe target
                  rw [at_, installed] at held
                  cases held
                  cases target
              · have number : Engine.syscallNumber call.entry.context = 293 :=
                  BitVec.eq_of_toNat_eq nr
                rw [number] at ran
                obtain ⟨v, out, _, ⟨_, same⟩ | _⟩ :=
                  ForkHistory.pid1_pipe2_fds cur noKvm noRes ran
                · exact ⟨table (.of_fdsEq (S := fun _ => False) same),
                    noGatePipes_of_table (u := {s with external := r.kernel}) hinit htbl same
                      empty⟩
                · exfalso
                  have observed : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧
                      c.nr = 293 := by
                    simp [Edge.call, cur, pending, nr]
                  obtain ⟨c, observed, cnr⟩ := observed
                  exact reply_returned mi call out (pipe2_tasks ran) done observed
                    ((calls c observed).2 cnr)
            · obtain rfl := Option.some.inj (f0.symm.trans found)
              rw [ph0] at phase
              cases phase
            · obtain rfl := Option.some.inj (f0.symm.trans found)
              rw [ph0] at phase
              cases phase
            · obtain rfl := Option.some.inj (f0.symm.trans found)
              rw [ph0] at phase
              cases phase
        · cases listed
      · cases completed
    | run _ | schedule _ | resume _ _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ =>
      simp [Sub.Pid1OpenSites.fdReply] at completed

theorem replies_of_frame {h s w d u es} (frame : Sub.Pid1OpenSites.Pid1FdsFrame)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (step : Engine.step P s d = .next u es)
    (kind : (∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a)
    (calls : ∀ c, (Edge.mk s d u es).call = some c →
      c.tid = pid1 ∧ (c.nr = 293 → c.result = none))
    (empty : NoGatePipes s) : NoGatePipes u :=
  replies_of_history inv mi machines step kind calls empty

/-- `OverflowCleanup` at the successor of a quiet edge. The monitor decides the phase and the
attempt clause. The pipe clause follows from the source's, across every decision but a reply or a
resume (`replies`, where every call is PID 1's and no `pipe2` returns), unless PID 1 arrives at
the cleanup entry or at a truncating open with no truncation attempted yet (`arrival`). A first
overflow needs an attempt (`fresh`). -/
theorem overflow_of_quiet {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (fresh : (monAt installed h).active.bind ((monAt installed h).attempts[·]?) = none →
      ¬ DeadlineOverflow ⟨s,d,u,es⟩)
    (replies : OverflowSeen h → ((∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a) →
      (∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 ∧ (c.nr = 293 → c.result = none)) →
      NoGatePipes s → NoGatePipes u)
    (arrival : OverflowSeen h → (monAt installed h).truncateAttempted = false →
      u.external.current = some pid1 →
      u.RIP.toNat ∈ ReleasePC.cleanup :: ReleasePC.truncateOpens →
      ¬(s.external.current = some pid1 ∧
        s.RIP.toNat ∈ ReleasePC.cleanup :: ReleasePC.truncateOpens) → NoGatePipes u) :
    OverflowCleanup installed (h ++ [⟨s,d,u,es⟩]) u := by
  intro seen
  have previous : OverflowSeen h := by
    obtain ⟨e, mem, late⟩ := seen
    rcases List.mem_append.mp mem with old | last
    · exact ⟨e, old, late⟩
    · obtain rfl := List.mem_singleton.mp last
      exact (not_overflow_of_quiet inv quiet fresh late).elim
  obtain ⟨phase, attempt, closed⟩ := inv.endpoint.overflow previous
  rw [quiet.2.2.2.2]
  refine ⟨phase, attempt, ?_⟩
  intro cleanup
  have across (empty : NoGatePipes s) : NoGatePipes u := by
    by_cases kind : (∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a
    · exact replies previous kind (calls_after_overflow inv quiet previous) empty
    · exact noGatePipes_step mi step kind empty
  by_cases source : (s.external.current = some pid1 ∧
      s.RIP.toNat ∈ ReleasePC.cleanup :: ReleasePC.truncateOpens) ∨
      (monAt installed h).truncateAttempted = true
  · exact across (closed source)
  · rcases cleanup with ⟨cur, pc⟩ | tried
    · refine arrival previous ?_ cur pc (fun at_ => source (.inl at_))
      cases untried : (monAt installed h).truncateAttempted with
      | false => rfl
      | true => exact (source (.inr untried)).elim
    · exact (source (.inr tried)).elim

end ProvableZdr.Gate.Proof.QuietRest
