import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
import ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Attempt.Derive
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # PID 1 completes `clock_gettime(1)` only inside an attempt

`fresh_not_overflow`: a PID-1 `clock_gettime(1)` completed with result 0 (a `DeadlineOverflow`
edge, or any such completion) finds the monitor with an active attempt. This is the second
conjunct of `quietSessionRest_uncovered`.

* The saved call is measured (`Pid1Ctx`). Its number 228 is issued only at `0x400328`
  (`Coverage.syscallRows`), so PID 1's issuing context is at `0x400328`.
* The kept row `clockWrap`, anchored at the CALL `0x4036db` and live on the wrapper
  `0x400310..0x400328`, says that since PID 1's last step at `0x4036db` every context of PID 1 in
  the gate text was on the wrapper or at `0x4036db`. The only site PC there is `0x4036db`, so the
  site is `.deadlines` (`clock_site`).
* `reached_deadlines_site` gives the last selected `0x4036db` source. With the entry cut there
  (`ClockEntryCut`), the deadlines stage walk (`DeadlinesForward`) reaches the source. PID 1 is
  not in user mode there, so the stage is `pendingClock`, whose monitor has the attempt active.

`ClockEntryCut` is `Pid1Prov.prepClockEntry_of_source` verbatim. That proof sits above
`Machine/Invariant.lean` (`PrepSource` imports `DeadlinesEntry`), so it is a premise here. -/

namespace ProvableZdr.Gate.Proof.QuietPid1
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup
open ProvableZdr.Gate.Contracts.Attempt Sub.Kept

set_option quotPrecheck false
local notation "Stage" =>
  privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward ProvableZdr.Gate.Proof.Launch.DeadlinesStage
local notation "AtCall" =>
  privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward ProvableZdr.Gate.Proof.Launch.DeadlinesStage.atCall
local notation "MonMk" =>
  privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward ProvableZdr.Gate.Proof.Launch.MonStarting.mk
local notation "Along" =>
  privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward ProvableZdr.Gate.Proof.Launch.deadlinesStage_along
local notation "SoloAtClock" =>
  privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward ProvableZdr.Gate.Proof.Launch.solo_of_clock_entry

/-- Proved: `Pid1Prov.prepClockEntry_of_source`: at the clock CALL
`0x4036db` the monitor is starting the attempt, with its pipes ready. -/
def ClockEntryCut : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x4036db → Launch.DeadlinesEntryCut h s

/-! ## The engine's parts from the source facts -/

theorem parts_of_source {h s} (src : SourceFacts h s) : Parts h s :=
  ⟨src.machine, src.extra.prefixData src.machine, src.extra.noKvmDevice, src.extra.liveFrames,
    src.extra.stack, src.extra.stop, src.extra.pid1Frames, src.extra.pid1Frames.2.2.2.2, src.extra.pid1Calls⟩

theorem past_of_source {h s} (src : SourceFacts h s) :
    ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := by
  intro pre x tail split
  obtain ⟨⟨mi, extra⟩, _⟩ := src.past split
  exact ⟨mi, extra.prefixData mi, extra.noKvmDevice, extra.liveFrames, extra.stack, extra.stop,
    extra.pid1Frames, extra.pid1Frames.2.2.2.2, extra.pid1Calls⟩

/-- The source facts at the source of an earlier edge. -/
theorem source_split {h s pre x tail} (src : SourceFacts h s) (split : h = pre ++ x :: tail) :
    SourceFacts pre x.before := by
  obtain ⟨⟨mi, extra⟩, _⟩ := src.past split
  exact ⟨mi, extra, fun {p y rest} eq =>
    src.past (pre := p) (tail := rest ++ x :: tail) (by simp [split, eq])⟩

/-! ## Site PCs -/

/-- The PCs at which `enterSite` names a site. -/
def sitePCs : List Nat :=
  ReleasePC.failHeaders ++ [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document,
    ReleasePC.load, ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd,
    ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal,
    ReleasePC.replyAES, ReleasePC.launchReturn, ReleasePC.cleanup, ReleasePC.overflowCleanup]

theorem sitePCs_reached : sitePCs.all (fun pc => ReleasePC.reached pc) = true := by decide +kernel

/-- `enterSite` names a site only for selected PID 1 at a site PC. -/
theorem enterSite_some {s : KernelState} (found : enterSite s ≠ none) :
    Control.selected s ∧ s.RIP.toNat ∈ sitePCs := by
  unfold enterSite at found
  split at found
  · exact absurd rfl found
  · rename_i active
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Classical.not_not] at active
    refine ⟨⟨active.1, by simpa using active.2⟩, ?_⟩
    split at found
    · rename_i fh
      exact List.mem_append_left _ fh
    · split at found <;>
        first
        | exact absurd rfl found
        | (rename_i eq; rw [eq]; decide)

theorem enterSite_clock {s : KernelState} (sel : Control.selected s) (rip : s.RIP = 0x4036db) :
    enterSite s = some .deadlines := by
  simp [enterSite, sel.1, sel.2, rip]

/-- PID 1 out of user mode names no site. -/
theorem enterSite_unselected {s : KernelState} (off : ¬ Control.selected s) : enterSite s = none :=
  Classical.byContradiction fun found => off (enterSite_some found).1

/-! ## The clock wrapper row -/

/-- The clock wrapper `0x400310..0x400328` (its SYSCALL), entered by the CALL at `0x4036db`. -/
def clockWrap : Row where
  anchors := [Span.at 0x4036db]
  live := [⟨0x400310, 0x400328, []⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clockWrap_closed : clockWrap.closed = true := by kept_closed clockWrap

/-- On the row's spans the only site PC is `0x4036db`. -/
theorem clockWrap_sites : (clockWrap.live ++ clockWrap.anchors).all (fun p =>
    sitePCs.all fun pc => pc == 0x4036db || !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi))) = true := by
  decide +kernel

theorem site_on_clockWrap {g : List Edge} {ctx : ThreadContext}
    (on : ∃ p ∈ clockWrap.live ++ clockWrap.anchors, onSpan g ctx p) (mem : ctx.RIP.toNat ∈ sitePCs) :
    ctx.RIP.toNat = 0x4036db := by
  obtain ⟨p, pm, lo, hi, _⟩ := on
  have row := List.all_eq_true.mp (List.all_eq_true.mp clockWrap_sites p pm) _ mem
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at row
  omega

/-- The site fold over edges each of which names no site or `.deadlines` keeps `.deadlines`. -/
theorem fold_deadlines (rest : List Edge)
    (each : ∀ x ∈ rest, enterSite x.before = none ∨ enterSite x.before = some .deadlines) :
    rest.foldl (fun site e => (enterSite e.before).getD site) Site.deadlines = .deadlines := by
  induction rest with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rcases each x List.mem_cons_self with none | some
    · rw [none, Option.getD_none]
      exact ih fun y mem => each y (List.mem_cons_of_mem _ mem)
    · rw [some, Option.getD_some]
      exact ih fun y mem => each y (List.mem_cons_of_mem _ mem)

/-- PID 1's issuing context on the clock wrapper puts the history at the deadlines site. -/
theorem clock_site {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (unsel : ¬ Control.selected s) (here : Here s ctx)
    (lo : 0x400310 ≤ ctx.RIP.toNat) (hi : ctx.RIP.toNat ≤ 0x400328) : siteAt h s = .deadlines := by
  have holds := Row.holds_of_regs clockWrap clockWrap_closed (by simp [clockWrap]) rfl
    (by simp [clockWrap]) inv (parts_of_source src) (past_of_source src)
  obtain ⟨h0, e0, w0, rest, i, rfl, _, _, sel0, anch, _, _, stay, _⟩ :=
    holds ctx here ⟨⟨0x400310, 0x400328, []⟩, by simp [clockWrap], lo, hi, List.nil_prefix⟩
  have rip0 : e0.before.RIP = 0x4036db := by
    rcases anch with ⟨_, p, pm, plo, phi, _⟩ | ⟨p, pm, _⟩
    · simp only [clockWrap, List.mem_cons, List.mem_nil_iff, or_false] at pm
      subst pm
      have l : 0x4036db ≤ e0.before.RIP.toNat := plo
      have r : e0.before.RIP.toNat ≤ 0x4036db := phi
      exact BitVec.eq_of_toNat_eq (by
        rw [show (0x4036db : BitVec 64).toNat = 0x4036db from rfl]; omega)
    · simp [clockWrap] at pm
  have each : ∀ x ∈ rest, enterSite x.before = none ∨ enterSite x.before = some .deadlines := by
    intro x mem
    cases mark : enterSite x.before with
    | none => exact .inl rfl
    | some site =>
      have found : enterSite x.before ≠ none := by rw [mark]; simp
      obtain ⟨sel, pcs⟩ := enterSite_some found
      obtain ⟨pre, post, split⟩ := List.append_of_mem mem
      have reached : ReleasePC.reached (ThreadContext.capture x.before).RIP.toNat = true :=
        List.all_eq_true.mp sitePCs_reached _ pcs
      have on := stay pre x post split _ (here_capture sel) reached
      have ip := site_on_clockWrap on pcs
      rw [← mark]
      exact .inr (enterSite_clock sel (BitVec.eq_of_toNat_eq ip))
  unfold siteAt
  rw [enterSite_unselected unsel, Option.getD_none, List.foldl_append, List.foldl_cons,
    enterSite_clock sel0 rip0, Option.getD_some]
  exact fold_deadlines rest each

/-! ## The clock completion -/

/-- PID 1's clock call: the saved entry, issued at `0x400328`. -/
theorem clock_entry {s d u es} {c : Call} (mi : MachineInv s) (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1)
    (nr : c.nr = 228) :
    ∃ task entry, s.external.task? pid1 = some task ∧
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) ∧
      (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400328 := by
  obtain ⟨tid, cnr, args, cres⟩ := c
  change tid = pid1 at who
  subst who
  change cnr = 228 at nr
  subst nr
  have saved : ∃ task entry, s.external.task? pid1 = some task ∧
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) ∧
      (Engine.syscallNumber entry.context).toNat = 228 := by
    rcases call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
    · obtain ⟨ref, _, number, _, _⟩ := call_reply dec call
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup ref
      exact ⟨ref.task, ref.entry, found, .inl phase, number.symm⟩
    · obtain ⟨_, task, entry, wait, found, phase, number, _, _⟩ := call_resume dec call
      exact ⟨task, entry, found, .inr ⟨wait, phase⟩, number.symm⟩
  obtain ⟨task, entry, found, phase, number⟩ := saved
  have measured : Coverage.MeasuredEntry entry := by
    rcases phase with pending | ⟨wait, blocked⟩
    · exact mi.pid1Ctx.pending found pending
    · exact mi.pid1Ctx.blocked found blocked
  obtain ⟨pc, ret, regs, _, _⟩ := measured
  have row := regs.row
  rw [number] at row
  have at328 : pc.toNat = 0x400328 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at row
    omega
  refine ⟨task, entry, found, phase, ?_⟩
  change (BitVec.sub entry.returnPoint.rip (2 : BitVec 64)).toNat = 0x400328
  rw [ret]
  change (pc + 2 - 2).toNat = 0x400328
  rw [BitVec.add_sub_cancel]
  exact at328

/-- Conjunct 2 of `quietSessionRest_uncovered`: with no active attempt, PID 1 completes no
`clock_gettime(1)` with result 0, so the edge is no deadline overflow. -/
theorem fresh_not_overflow (entryCut : ClockEntryCut) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) :
    (monAt installed h).active.bind ((monAt installed h).attempts[·]?) = none →
      ¬ DeadlineOverflow ⟨s,d,u,es⟩ := by
  rintro fresh ⟨c, t, call, who, nr, clock, res, time, _⟩
  obtain ⟨task, entry, found, phase, ip⟩ := clock_entry src.machine call who nr
  have notUser : ∀ t', s.external.task? pid1 = some t' → t'.phase ≠ .user := by
    intro t' hit user
    obtain rfl := Option.some.inj (hit.symm.trans found)
    rcases phase with pending | ⟨_, blocked⟩
    · rw [pending] at user; cases user
    · rw [blocked] at user; cases user
  have unsel : ¬ Control.selected s := by
    intro sel
    have any := sel.2
    rw [found] at any
    rcases phase with ph | ⟨_, ph⟩ <;> simp [ph, Task.Phase.isUser] at any
  have here : Here s (Pid1Prov.savedIssueContext entry) := by
    refine .inr ⟨task, entry, found, ?_, rfl⟩
    rcases phase with pending | ⟨wait, blocked⟩
    · exact .inl pending
    · exact .inr (.inl ⟨wait, blocked⟩)
  have site := clock_site inv src unsel here (by omega) (by omega)
  rcases Launch.reached_deadlines_site inv site with ⟨sel, _⟩ |
    ⟨pre, e0, after, v, split, inv0, sel0, rip0, noAfter, noEnd⟩
  · exact unsel sel
  · subst split
    have cut0 := entryCut inv0 (source_split src rfl) sel0 rip0
    obtain ⟨keys, i, phase0, pipes0⟩ := cut0.starting
    obtain ⟨trunc0, act0, q, at0, child0, reply0, _, _⟩ :=
      Launch.monAt_starting_invariants inv0.endpoint.monitor phase0
    have init : Stage pre e0.before :=
      AtCall keys i q (SoloAtClock inv0 sel0 rip0) rip0 cut0.rdi cut0.noNotify
        (MonMk phase0 act0 at0 (pipes0 q at0) child0 reply0 trunc0)
    have stage : Stage (pre ++ e0 :: after) s := Along inv init noAfter noEnd
    rcases stage with ⟨_, _, _, solo⟩ | ⟨_, _, _, _, solo⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mon⟩ | ⟨_, solo⟩ | ⟨solo⟩
    · obtain ⟨t', hit, user⟩ := solo.user
      exact notUser t' hit user
    · obtain ⟨t', hit, user⟩ := solo.user
      exact notUser t' hit user
    · obtain ⟨_, active, attempt, _⟩ := mon
      simp [active, attempt] at fresh
    · obtain ⟨t', hit, user⟩ := solo.user
      exact notUser t' hit user
    · obtain ⟨t', hit, user⟩ := solo.user
      exact notUser t' hit user

end ProvableZdr.Gate.Proof.QuietPid1
