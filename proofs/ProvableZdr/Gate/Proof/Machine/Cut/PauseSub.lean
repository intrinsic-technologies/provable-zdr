import ProvableZdr.Gate.Proof.Machine.Cut.TerminalPauseRun
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause
import ProvableZdr.Gate.Contracts.Attempt.Observe
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory

import ProvableZdr.Gate.Proof.Sub.MTruncate.OpenResult
import ProvableZdr.Gate.Proof.Sub.MTruncate.RoutedWired
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

/-! # The guard before PID 1's terminal pause

The cleanup tail reaches the SUB at `0x4000a4` through a tested truncating open.
PID 1's child flag excludes the early return. A successful truncation or an absent
file puts the monitor in the paused phase, which persists to the SUB. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open X86 X86Proofs
open Sub.Kept

namespace PauseSub

/-! ## The monitor keeps a finished truncation -/

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- A finished truncation: the attempt is recorded and the session is paused. -/
structure Finished (a : Monitor) : Prop where
  attempted : a.truncateAttempted = true
  paused : a.session.phase = .paused

theorem advance_paused {s : Session} (paused : s.phase = .paused) (input : Input) :
    Advance s input = s := by
  rw [Contracts.Attempt.advance_def]
  cases input <;> simp only [paused]

theorem step_paused {s : Session} (paused : s.phase = .paused) (input : Input) :
    (step s input).phase = .paused := by
  have ok := (Contracts.Attempt.advance_terminal (q := ({beginAt := 0} : Attempt)) (input := input)
    (.inr (.inr paused))).2
  rw [Contracts.Attempt.step_eq_advance s input ok, advance_paused paused input]
  exact paused

namespace Finished

theorem congr {a b : Monitor} (old : Finished a)
    (att : a.truncateAttempted = true → b.truncateAttempted = true) (ses : b.session = a.session) :
    Finished b :=
  ⟨att old.attempted, by rw [ses]; exact old.paused⟩

theorem modify {a : Monitor} (old : Finished a) (f : Attempt → Attempt) :
    Finished (ModifyAttempt a f) := by
  rw [Contracts.Attempt.modifyAttempt_def]
  split <;> exact old.congr id rfl

theorem feed {a : Monitor} (old : Finished a) (input : Input) : Finished (Feed a input) := by
  have ps := step_paused old.paused input
  have pa := old.paused
  rw [Contracts.Attempt.feed_def]
  simp only [Id.run, pure]
  generalize step a.session input = s at ps ⊢
  repeat' split
  all_goals first
    | (exfalso; simp_all; done)
    | exact ⟨old.attempted, ps⟩
    | (refine ⟨?_, ?_⟩ <;> simp_all)

theorem acceptBytes {a : Monitor} (old : Finished a) (bs : ByteArray) :
    Finished (ProvableZdr.Spec.Gate.acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact old.congr id rfl
    | (refine Finished.modify ?_ _; exact old.congr id rfl)

theorem fileStep {a : Monitor} (old : Finished a) {e : Edge} {c : Call} {n : Int} :
    Finished (FileStep a e c n) := by
  rw [Contracts.Attempt.fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact old
    | exact old.congr id rfl
    | exact old.feed _
    | (refine Finished.feed ?_ _; exact old.congr id rfl)

theorem requestStep {a : Monitor} (old : Finished a) {q : Attempt} {e : Edge} {c : Call} {n : Int} :
    Finished (RequestStep a q e c n) := by
  rw [Contracts.Attempt.requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact old
    | exact old.congr id rfl
    | exact old.feed _
    | exact old.modify _
    | (refine Finished.feed ?_ _
       first
         | exact old.congr id rfl
         | exact old.modify _
         | exact Finished.congr (old.modify _) id rfl)

set_option maxHeartbeats 4000000 in
/-- Observing any edge keeps a finished truncation. -/
theorem observe {model : Model} {a : Monitor} {e : Edge} (old : Finished a) :
    Finished (ProvableZdr.Spec.Gate.observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine Contracts.Attempt.inv_bind_forIn _ _ _ _ old ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals try (exact hb)
    all_goals try (exact hb.congr id rfl)
    all_goals try (exact hb.acceptBytes _)
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine Contracts.Attempt.inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw)
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | (exact hb.congr id rfl)
          | (exact hb.feed _)
          | (refine Finished.feed ?_ _; exact hb.congr id rfl)
          | (refine Finished.feed ?_ _; exact hb.congr (fun _ => rfl) rfl)
          | (refine Finished.feed ?_ _; exact (hb.feed .fatal).congr (fun _ => rfl) rfl)
          | (exact hb.fileStep)
          | (exact hb.requestStep)
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr id rfl)
      · exact hJ _ _ hb

end Finished

/-- A finished truncation stays finished along any later edges. -/
theorem finished_append {m : Model} : ∀ {l : List Edge}, Finished (monAt m l) → ∀ xs : List Edge,
    Finished (monAt m (l ++ xs))
  | l, old, [] => by rw [List.append_nil]; exact old
  | l, old, x :: xs => by
    have snoc : monAt m (l ++ [x]) =
        {ProvableZdr.Spec.Gate.observe m (monAt m l) x with pos := (monAt m l).pos + 1} := by
      simp [monAt, monitor, List.foldl_append]
    have one : Finished (monAt m (l ++ [x])) := by
      rw [snoc]; exact (Finished.observe old).congr id rfl
    rw [show l ++ x :: xs = (l ++ [x]) ++ xs by simp]
    exact finished_append one xs

/-! ## The row of the branches that decide how `gate_cleanup` returns -/

/-- Anchors: the CHILD test (`jne 0x4005f7`) and the three tests of the truncating `open`'s
result (`js 0x4008d1`, `jns 0x400908`, `jne 0x40090e`), all in `gate_cleanup` called at
`0x40008a`. Live: their on-row arms, the close wrapper, the epilogue, `wipe_images`, and
`gate_stop` up to its BSS wipe. -/
def checkTail : Row where
  anchors := [⟨0x4005f7, 0x4005f7, [0x40008a]⟩, ⟨0x4008d1, 0x4008d1, [0x40008a]⟩,
    ⟨0x400908, 0x400908, [0x40008a]⟩, ⟨0x40090e, 0x40090e, [0x40008a]⟩]
  live := [⟨0x40008f, 0x4000a4, []⟩, ⟨0x4008d3, 0x4008e5, [0x40008a]⟩,
    ⟨0x400910, 0x400910, [0x40008a]⟩, ⟨0x400047, 0x400082, [0x40008f]⟩,
    ⟨0x400220, 0x400234, [0x4008d6, 0x40008a]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTail_closed : checkTail.closed = true := by kept_closed checkTail

private theorem rip_of_on1 {h : List Edge} {ctx : LinuxUser.Machine.ThreadContext} {pc : Nat} {chain : List Nat}
    (on : onSpan h ctx ⟨pc, pc, chain⟩) : ctx.RIP.toNat = pc ∧ chain <+: callSites h := by
  obtain ⟨lo, hi, ch⟩ := on
  exact ⟨by dsimp only at lo hi; omega, ch⟩

/-! ## The truncating `open` finishes the truncation -/

/-- A fatal input from any phase but `retryTruncate` leaves the session `truncating` or `paused`. -/
theorem fatal_phase (s : Session) (ok : s.phase ≠ .retryTruncate) :
    (step s .fatal).phase = .truncating ∨ (step s .fatal).phase = .paused := by
  have ha : (Advance s .fatal).phase = .truncating ∨ (Advance s .fatal).phase = .paused := by
    rw [Contracts.Attempt.advance_def]
    cases hsp : s.phase <;> simp_all [Contracts.Attempt.pause_def]
  have hr : Reading (Advance s .fatal).phase = false := by
    rcases ha with ha | ha <;> rw [ha] <;> simp [Contracts.Attempt.reading_def]
  rw [Contracts.Attempt.step_eq_advance s .fatal hr]
  exact ha

/-- A `done` or `absent` truncation result, fed to an attempted truncation that is `truncating` or
already `paused`, finishes it. -/
theorem truncate_finished {x : Monitor} (att : x.truncateAttempted = true)
    (ph : x.session.phase = .truncating ∨ x.session.phase = .paused) {r : TruncateResult}
    (good : r = .done ∨ r = .absent) : Finished (Feed x (.truncateResult r)) := by
  have ps : (step x.session (.truncateResult r)).phase = .paused := by
    rcases ph with ph | ph
    · have ok := (Contracts.Attempt.advance_terminal (q := ({beginAt := 0} : Attempt))
        (input := .truncateResult r) (.inl ph)).2
      rw [Contracts.Attempt.step_eq_advance _ _ ok, Contracts.Attempt.advance_def, ph]
      rcases good with rfl | rfl <;> simp only [Contracts.Attempt.emit_def]
    · exact step_paused ph _
  rw [Contracts.Attempt.feed_def]
  simp only [Id.run, pure]
  generalize step x.session (.truncateResult r) = s at ps ⊢
  repeat' split
  all_goals first
    | (exfalso; simp_all; done)
    | exact ⟨att, ps⟩
    | (refine ⟨?_, ?_⟩ <;> simp_all)

private def FinOrInvalid (b : Monitor) : Prop :=
  b.valid = true → Finished b

/-- The monitor's view of a completed truncating `open` of PID 1 with a non-negative or `-2`
result: unless it rejects the edge, the truncation is finished. The walk of
`Sub.MTruncate.observe_truncate_terminal`. -/
theorem observe_truncate_finished {m : Model} {a : Monitor} {e : Edge} {c : Call} {n : Int}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) (flags : c.args.arg2 = 0x80201)
    (result : c.result = some n) (good : 0 ≤ n ∨ n = -2)
    (valid : (ProvableZdr.Spec.Gate.observe m a e).valid = true) :
    Finished (ProvableZdr.Spec.Gate.observe m a e) := by
  suffices main : FinOrInvalid (ProvableZdr.Spec.Gate.observe m a e) from main valid
  unfold Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine Launch.forIn_change (P := fun _ => True) (Q := FinOrInvalid) _ _ _ _ trivial
    (fun _ _ _ => trivial) ?_
  intro b _
  inv_have_step
  split
  change_jp1_step (fun _ : Monitor => True)
  · intro r b _
    refine Launch.forIn_change (P := fun _ => True) (Q := FinOrInvalid) _ _ _ _ trivial
      (fun _ _ _ => trivial) ?_
    intro b _
    simp (config := { decide := true }) only [call, pid, nr, flags, result, bne_self_eq_false,
      Bool.false_eq_true, ite_false, Nat.reduceBEq, Bool.or_false, Bool.false_and,
      beq_self_eq_true, Bool.and_self, ite_true]
    split
    · intro bad; cases bad
    · intro _
      refine truncate_finished rfl ?_ ?_
      · dsimp only
        split
        · first | (left; assumption) | simp_all
        · rw [Launch.feed_session]
          apply fatal_phase
          intro hr
          simp_all
      · rcases good with g | g
        · left; simp [g]
        · right; subst g; simp
  · intro J hJ
    split
    · repeat inv_have_step
      exact hJ _ _ trivial
    · exact hJ _ _ trivial

/-- At the tests of the truncating `open`'s result, a non-negative result (SF clear at
`js 0x4008d1` or `jns 0x400908`) or `-2` (ZF set at `jne 0x40090e`) means the monitor's truncation
is finished: the monitor fed `.done` or `.absent` at that `open`, and kept the finished truncation
since. -/
theorem checked_finished {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (chain : [0x40008a] <+: callSites h)
    (flags : ((s.RIP = 0x4008d1 ∨ s.RIP = 0x400908) ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = false) ∨
      (s.RIP = 0x40090e ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true)) :
    Finished (monAt installed h) := by
  obtain ⟨pre, e, post, c, n, hEq, call, pid, nr, fl, result, good⟩ :=
    Sub.MTruncate.openResultTested inv sel chain flags
  have whole : h = (pre ++ [e]) ++ post := by rw [hEq]; simp
  have snoc : monAt installed (pre ++ [e]) =
      {ProvableZdr.Spec.Gate.observe installed (monAt installed pre) e with
        pos := (monAt installed pre).pos + 1} := by
    simp [monAt, monitor, List.foldl_append]
  have valid : (monAt installed (pre ++ [e])).valid = true :=
    Launch.monAt_valid_prefix installed (pre ++ [e]) post (whole ▸ inv.endpoint.monitor)
  rw [snoc] at valid
  have one : Finished (monAt installed (pre ++ [e])) := by
    rw [snoc]
    exact (observe_truncate_finished call pid nr fl result good valid).congr id rfl
  rw [whole]
  exact finished_append one post

/-! ## F3 -/

/-- At its last branch, PID 1 took the on-row arm; the truncation it records is finished. -/
theorem finished_at_sub {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x4000a4) : Finished (monAt installed h) := by
  have holds := Row.holds_regs checkTail checkTail_closed (by simp [checkTail]) rfl
    (by simp [checkTail]) inv
  have on : ∃ p ∈ checkTail.live, onSpan h (LinuxUser.Machine.ThreadContext.capture s) p :=
    ⟨⟨0x40008f, 0x4000a4, []⟩, by simp [checkTail],
      by show 0x40008f ≤ s.RIP.toNat; rw [ip]; decide,
      by show s.RIP.toNat ≤ 0x4000a4; rw [ip]; decide, List.nil_prefix⟩
  obtain ⟨h1, e1, w1, rest, i, hEq, inv1, dec, sel1, anch, _, _, stay, _⟩ :=
    holds _ (here_capture sel) on
  have anch' : ∃ p ∈ checkTail.anchors, onSpan h1 (LinuxUser.Machine.ThreadContext.capture e1.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [checkTail] at pm
  obtain ⟨p, pm, pon⟩ := anch'
  have reach : Reached installed (h1 ++ e1 :: rest) s := hEq ▸ inv.reached
  have step1 := (after_edge reach).1
  rw [dec] at step1
  -- An off-row target of `e1` contradicts the stay clause.
  have offRow : ∀ pc : Nat, e1.after.RIP.toNat = pc → e1.after.external = e1.before.external →
      ReleasePC.reached pc = true →
      (checkTail.live ++ checkTail.anchors).all
        (fun q => !(decide (q.lo ≤ pc) && decide (pc ≤ q.hi))) = true → False := by
    intro pc atPc ext rpc off
    have selU : Control.selected e1.after := by
      unfold Control.selected; rw [ext]; exact sel1
    obtain ⟨g, q, qm, qon⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
      (by rw [atPc]; exact rpc)
    exact not_on_of_all off atPc ⟨q, qm, qon⟩
  have m1 := inv1.endpoint.refined.machine
  have fin1 : Finished (monAt installed h1) := by
    simp only [checkTail, List.mem_cons, List.mem_nil_iff, or_false] at pm
    rcases pm with rfl | rfl | rfl | rfl <;> obtain ⟨ipN, ch⟩ := rip_of_on1 pon
    · -- `jne 0x4008e5` at `0x4005f7`: the on-row arm is the early return, ZF clear.
      have ip1 : e1.before.RIP = 0x4005f7 := BitVec.eq_of_toNat_eq ipN
      obtain ⟨ext, _, _, rip⟩ := Sub.MTruncate.jcc32_exec (cc := 5) (d := 0x2e8) (T := 0x4008e5)
        (F := 0x4005fd) m1 sel1 ip1 (by decide) (by decide) (by decide) (by decide +kernel)
        (by decide) (by decide) step1
      rw [condHolds_5, Sub.MTruncate.childFlagSetWired Pid1Prov.outputSpill inv1 sel1 ip1] at rip
      exact (offRow 0x4005fd (by rw [rip]; rfl) ext (by decide +kernel) (by decide)).elim
    · -- `js 0x4008e6` at `0x4008d1`: the on-row arm is the fall-through, SF clear.
      have ip1 : e1.before.RIP = 0x4008d1 := BitVec.eq_of_toNat_eq ipN
      obtain ⟨ext, _, _, rip⟩ := Sub.MTruncate.jcc8_exec (cc := 8) (d := 0x13) (T := 0x4008e6)
        (F := 0x4008d3) m1 sel1 ip1 (by decide) (by decide) (by decide) (by decide +kernel)
        (by decide) (by decide) step1
      rw [condHolds_8] at rip
      have sf : (StatusFlags.ofRFLAGS e1.before.RFLAGS).SF = false := by
        cases hsf : (StatusFlags.ofRFLAGS e1.before.RFLAGS).SF
        · rfl
        · rw [hsf] at rip
          exact (offRow 0x4008e6 (by rw [rip]; rfl) ext (by decide +kernel) (by decide)).elim
      exact checked_finished inv1 sel1 ch (.inl ⟨.inl ip1, sf⟩)
    · -- `jns 0x4008d3` at `0x400908`: the on-row arm is the jump, SF clear.
      have ip1 : e1.before.RIP = 0x400908 := BitVec.eq_of_toNat_eq ipN
      obtain ⟨ext, _, _, rip⟩ := Sub.MTruncate.jcc8_exec (cc := 9) (d := 0xc9) (T := 0x4008d3)
        (F := 0x40090a) m1 sel1 ip1 (by decide) (by decide) (by decide) (by decide +kernel)
        (by decide) (by decide) step1
      rw [condHolds_9] at rip
      have sf : (StatusFlags.ofRFLAGS e1.before.RFLAGS).SF = false := by
        cases hsf : (StatusFlags.ofRFLAGS e1.before.RFLAGS).SF
        · rfl
        · rw [hsf] at rip
          exact (offRow 0x40090a (by rw [rip]; rfl) ext (by decide +kernel) (by decide)).elim
      exact checked_finished inv1 sel1 ch (.inl ⟨.inr ip1, sf⟩)
    · -- `jne 0x400925` at `0x40090e`: the on-row arm is the fall-through, ZF set.
      have ip1 : e1.before.RIP = 0x40090e := BitVec.eq_of_toNat_eq ipN
      obtain ⟨ext, _, _, rip⟩ := Sub.MTruncate.jcc8_exec (cc := 5) (d := 0x15) (T := 0x400925)
        (F := 0x400910) m1 sel1 ip1 (by decide) (by decide) (by decide) (by decide +kernel)
        (by decide) (by decide) step1
      rw [condHolds_5] at rip
      have zf : (StatusFlags.ofRFLAGS e1.before.RFLAGS).ZF = true := by
        cases hzf : (StatusFlags.ofRFLAGS e1.before.RFLAGS).ZF
        · rw [hzf] at rip
          exact (offRow 0x400925 (by rw [rip]; rfl) ext (by decide +kernel) (by decide)).elim
        · rfl
      exact checked_finished inv1 sel1 ch (.inr ⟨ip1, zf⟩)
  rw [hEq]
  exact finished_append fin1 (e1 :: rest)

end PauseSub

/-- F3. PID 1 selected at `0x4000a4` is at the pause guard: the monitor's truncation is finished. -/
theorem pauseSubGuard : PauseSubGuard := by
  intro h s w inv _ sel ip
  have fin := PauseSub.finished_at_sub inv sel ip
  exact .inr ⟨fin.attempted, fin.paused⟩

end ProvableZdr.Gate.Proof.Cut
