import ProvableZdr.Gate.Proof.Sub.PhaseWindows.Sites
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.SleepRow
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.SleepPhase
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked

/-! # `SleepWindow`, the code half

At PID 1's saved sleep, `sleepRow` (`SleepRow.lean`) gives PID 1's last step `e0` at the fork
wrapper's RET 0x400216 under the CALL at 0x4037a5, and since `e0` PID 1 has stayed on the row:
the fork's tests, the three closes and the EINTR loop. Before `e0`, the last arrival at the RET is
the reply `F` to PID 1's fork (`ForkReplyBefore`, the statement of
`Sub.Kept.fork_reply_before`), and no PID-1 call completes between `F` and `e0`.

The register flow is `result_branch_of` (`RetWalk.lean`) at the `ResultSite`s (`Sites.lean`):
* the fork: from `e0`, the `js` 0x4037ad would leave the row for 0x403a61, so `rax ≥ 0`; the `je`
  0x4037b3 after it, on the same flags, would leave it for 0x404444, so `rax ≠ 0`. So the fork's
  result is positive. This covers the fork sign without `parentForkFlags`;
* every PID-1 call completed after `e0` was issued on the row, so it is a close (SYSCALL
  0x400232 under 0x4037d9, 0x4037fd or 0x403821) or the sleep (0x400349 under 0x403849). After a
  close the `js` would leave the row for 0x4057d3, so its result is `≥ 0`; after a sleep the loop's
  `je` falls through to 0x403854 unless the result is -4.
A branch that leaves the row is excluded by the `stay` clause at the next edge, or, at the end of
the history, by PID 1 holding its saved sleep (no visible context).

`sleepWindow_at` works at a state with source facts, which give the machine invariant and the
record parts along the history (`MachineAlong.of_src`, `PartsAlong.of_src`). It takes the other
main-proof facts as parameters, at states with source facts: a user-phase PID 1 is current
(`UserCurrentAt`), the handler premises, the saved sleep's caller (`SleepCallerAt`) and
`ForkReplyBeforeAt`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Census.Prov Sub.Kept Pid1OpenSites.Launch

/-! ## Premises -/

/-- PID 1's saved sleep is under the CALL at 0x403849 (from `NotOtherSleep` and
`LaunchStarting`, as in `ExecIsolation.sleepSite_of`). -/
def SleepCaller : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 230 →
    [0x403849] <+: callSites h

/-- `SleepCaller` at a state with source facts. -/
def SleepCallerAt : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 230 →
    [0x403849] <+: callSites h

/-- `UserCurrent` at a state with source facts. -/
def UserCurrentAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → ∀ t, s.external.task? pid1 = some t →
    t.phase = .user → s.external.current = some pid1

/-- `ForkReplyBefore` at a state with source facts (`Sub.Kept.fork_reply_before_src`). -/
def ForkReplyBeforeAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP = 0x400216 →
    ∃ pre p answers resumed es middle, h = (pre ++ [⟨p, .reply answers, resumed, es⟩]) ++ middle ∧
      (∃ call : KernelData.PendingSyscall p.external pid1,
        p.external.pendingSyscall? pid1 = some call ∧ Engine.syscallNumber call.entry.context = 57) ∧
      ∀ e ∈ middle, Control.scrubContext e.after = Control.scrubContext e.before

/-! ## Calls and contexts -/

/-- Adapted from Proof/Sub/ChildAssembly/WaitSite.lean:90-96 (`call_none_of_run`). -/
theorem call_none_run {e : Edge} {i : StepInputs} (d : e.decision = .run i) : e.call = none := by
  cases c : e.call with
  | none => rfl
  | some c' =>
    rcases Contracts.Attempt.call_cases c with ⟨a, d', _⟩ | ⟨a, d'⟩ <;> rw [d] at d' <;> cases d'

/-- Adapted from Proof/Sub/ChildAssembly/WaitSite.lean:108-119 (`call_entry`). -/
theorem call_entry {e : Edge} {c : Call} (call : e.call = some c) (who : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧
      c.result = (Contracts.Attempt.callValue e.after pid1).map BitVec.toInt := by
  rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩
  · obtain ⟨ref, _, nr, _, res⟩ := Contracts.Attempt.call_reply d call
    obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
    exact ⟨ref.task, ref.entry, who ▸ found, .inl phase, nr, who ▸ res⟩
  · obtain ⟨_, task, entry, w, found, phase, nr, _, res⟩ := Contracts.Attempt.call_resume d call
    exact ⟨task, entry, who ▸ found, .inr ⟨w, phase⟩, nr, who ▸ res⟩

/-- An edge that reports a call is not an instruction of PID 1. -/
theorem idle_of_call {x : Edge} {c : Call} (cx : x.call = some c) : parentInstruction x = none := by
  unfold parentInstruction
  rcases Contracts.Attempt.call_cases cx with ⟨a, d, _⟩ | ⟨a, d⟩ <;> rw [d]

/-- PID 1 holding a pending or blocked call shows no context. -/
theorem hidden_of_saved {s : KernelState} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task)
    (saved : task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) :
    Control.scrubContext s = none := by
  rcases saved with ph | ⟨_, ph⟩ <;> simp [Control.scrubContext, found, ph, bind, Option.bind]

/-- The call value is the visible context's `rax`. -/
theorem callValue_of_scrub {s : KernelState} {ctx : ThreadContext}
    (shown : Control.scrubContext s = some ctx) :
    Contracts.Attempt.callValue s pid1 = some (ctx.get .rax) := by
  unfold Control.scrubContext at shown
  unfold Contracts.Attempt.callValue
  cases row : s.external.task? pid1 with
  | none => simp [row] at shown
  | some t =>
    cases ph : t.phase with
    | user =>
      simp only [row, ph, Option.bind_eq_bind, Option.bind_some] at shown ⊢
      by_cases cur : (s.external.current == some pid1) = true
      · simp [cur, guard, Option.bind, pure] at shown
        rw [← shown]; rfl
      · simp [cur, guard, Option.bind] at shown
    | parked c =>
      simp only [row, ph, Option.bind_eq_bind, Option.bind_some] at shown ⊢
      simp [pure] at shown
      rw [shown]; rfl
    | _ => simp [row, ph] at shown

/-- A call value is read off a visible context. Adapted from
Proof/Sub/ChildAssembly/WaitSite.lean:127-140 (`visible_of_value`). -/
theorem visible_of_value {s : KernelState} {v : BitVec 64}
    (value : Contracts.Attempt.callValue s pid1 = some v)
    (user : ∀ t, s.external.task? pid1 = some t → t.phase = .user → s.external.current = some pid1) :
    ∃ ctx, Control.scrubContext s = some ctx := by
  unfold Contracts.Attempt.callValue at value
  cases row : s.external.task? pid1 with
  | none => simp [row] at value
  | some t =>
    cases ph : t.phase with
    | user =>
      exact ⟨_, Control.activeContext (user t row ph) (by simp [row, ph, Task.Phase.isUser])⟩
    | parked ctx => exact ⟨ctx, Pid1Stack.scrub_of_parked row ph⟩
    | _ => simp [row, ph] at value

/-- A PID-1 call that completes with a result leaves PID 1 visible at the entry's return point,
with the result in `rax`. Adapted from Proof/Sub/ChildAssembly/WaitSite.lean:142-165
(`completed_visible`), with the handler premises a parameter and the value added. -/
theorem completed_visible (handlers : Pid1HandlerPremises) {h w task entry n} {e : Edge} {c : Call}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (call : e.call = some c)
    (found : e.before.external.task? pid1 = some task)
    (saved : task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait)
    (result : c.result = (Contracts.Attempt.callValue e.after pid1).map BitVec.toInt)
    (res : c.result = some n)
    (user : ∀ t, e.after.external.task? pid1 = some t → t.phase = .user →
      e.after.external.current = some pid1) :
    ∃ ctx, Control.scrubContext e.after = some ctx ∧ ctx.RIP = entry.returnPoint.rip ∧
      (ctx.get .rax).toInt = n := by
  have noRun : ∀ i, e.decision = .run i → ¬Control.selected e.before := by
    intro i d
    rw [call_none_run d] at call
    cases call
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step handlers inv mi step noRun
  rw [res] at result
  obtain ⟨v, value, vn⟩ := Option.map_eq_some_iff.mp result.symm
  obtain ⟨ctx, seen⟩ := visible_of_value value user
  have rax : ctx.get .rax = v := Option.some.inj ((callValue_of_scrub seen).symm.trans value)
  rcases frame.visible ctx seen with old | ⟨t, en, v', row, carried, rfl⟩
  · rcases saved with ph | ⟨_, ph⟩ <;>
      simp [Control.scrubContext, found, ph, bind, Option.bind] at old
  · cases Option.some.inj (row.symm.trans found)
    have same : en = entry := by
      rcases saved with ph | ⟨_, ph⟩ <;> rw [ph] at carried <;> simp [Coverage.Carries] at carried <;>
        exact carried.symm
    subst same
    exact ⟨_, seen, rfl, by rw [rax]; exact vn⟩

/-! ## Histories -/

/-- The source of the edge after `x` (or the end of the history) is `x`'s target. -/
theorem head_after {pre : List Edge} {x : Edge} {L : List Edge} {s : KernelState}
    (reach : Reached installed (pre ++ x :: L) s) : L.head?.elim s Edge.before = x.after := by
  obtain ⟨-, next⟩ := after_edge reach
  rcases next with ⟨rfl, rfl⟩ | ⟨z, post, rfl, zb⟩
  · rfl
  · exact zb

/-- The invariant at the target of an edge of the history. -/
theorem inv_after {h s w pre x post} (inv : Invariant installed h s w) (split : h = pre ++ x :: post) :
    ∃ w', Invariant installed (pre ++ [x]) x.after w' := by
  obtain ⟨-, next⟩ := after_edge (split ▸ inv.reached)
  rcases next with ⟨rfl, rfl⟩ | ⟨z, post', rfl, zb⟩
  · exact ⟨w, by subst split; exact inv⟩
  · obtain ⟨w', inv'⟩ := inv_split inv (show h = (pre ++ [x]) ++ z :: post' by rw [split]; simp)
    exact ⟨w', zb ▸ inv'⟩

/-- The source facts at the target of an edge of the history. -/
theorem src_after {h s pre x post} (reach : Reached installed h s) (src : SourceFacts h s)
    (split : h = pre ++ x :: post) : SourceFacts (pre ++ [x]) x.after := by
  obtain ⟨-, next⟩ := after_edge (split ▸ reach)
  rcases next with ⟨rfl, rfl⟩ | ⟨z, post', rfl, zb⟩
  · subst split; exact src
  · exact zb ▸ src_prefix src (show h = (pre ++ [x]) ++ z :: post' by rw [split]; simp)

/-- PID 1's visible context is kept along `middle`: at its source as at the end. -/
theorem scrub_chain : ∀ (middle : List Edge) {pre : List Edge} {F : Edge} {s : KernelState},
    Reached installed ((pre ++ [F]) ++ middle) s →
    (∀ e ∈ middle, Control.scrubContext e.after = Control.scrubContext e.before) →
    Control.scrubContext F.after = Control.scrubContext s ∧
      ∀ x ∈ middle, Control.scrubContext x.before = Control.scrubContext s
  | [], pre, F, s, reach, _ => by
    have reach' : Reached installed (pre ++ F :: []) s := by simpa using reach
    have last : s = F.after := head_after reach'
    subst last
    exact ⟨rfl, fun _ m => nomatch m⟩
  | y :: ys, pre, F, s, reach, peers => by
    have reach' : Reached installed (pre ++ F :: y :: ys) s := by simpa using reach
    have yb : y.before = F.after := head_after reach'
    obtain ⟨hy, hys⟩ := scrub_chain ys (pre := pre ++ [F]) (F := y) (by simpa using reach)
      (fun e m => peers e (List.mem_cons_of_mem _ m))
    have py := peers y List.mem_cons_self
    refine ⟨by rw [← yb, ← py, hy], ?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m'
    · rw [← py, hy]
    · exact hys x m'

/-! ## The fork's reply -/

/-- From `ForkReplyBefore`: PID 1's fork completes on `F` with the value of `rax` at the RET,
and no PID-1 call completes after `F` before the RET step. -/
theorem fork_arrival (reply : ForkReplyBeforeAt) {h0 : List Edge} {e0 : Edge} {w0 : Cursor}
    (inv0 : Invariant installed h0 e0.before w0) (src0 : SourceFacts h0 e0.before)
    (sel0 : Control.selected e0.before) (ip0 : e0.before.RIP = 0x400216) :
    ∃ (pre : List Edge) (F : Edge) (mid : List Edge) (c : Call), h0 = pre ++ F :: mid ∧
      F.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧
      c.result = some ((ThreadContext.capture e0.before).get .rax).toInt ∧
      ∀ x ∈ mid, ∀ c' : Call, x.call = some c' → c'.tid ≠ pid1 := by
  obtain ⟨pre, p, answers, resumed, es, middle, split, ⟨call, pending, nr⟩, peers⟩ :=
    reply inv0 src0 sel0 ip0
  have reach : Reached installed ((pre ++ [⟨p, .reply answers, resumed, es⟩]) ++ middle) e0.before :=
    split ▸ inv0.reached
  obtain ⟨hF, hmid⟩ := scrub_chain middle reach peers
  have shownS := Control.activeContext sel0.1 sel0.2
  rw [shownS] at hF
  obtain ⟨result, observed⟩ : ∃ result, (Edge.mk p (.reply answers) resumed es).call =
      some ⟨pid1, (Engine.syscallNumber call.entry.context).toNat,
        Engine.syscallArguments call.entry.context, result⟩ := by
    simp [Edge.call, call.selected, pending]
  obtain ⟨_, _, _, _, res⟩ := Contracts.Attempt.call_reply rfl observed
  change result = (Contracts.Attempt.callValue resumed pid1).map BitVec.toInt at res
  rw [callValue_of_scrub hF] at res
  refine ⟨pre, _, middle, _, by rw [split]; simp, observed, rfl, by simp [nr], res, ?_⟩
  intro x m c' cx who
  obtain ⟨task, entry, found, saved, -⟩ := call_entry cx who
  have := hmid x m
  rw [hidden_of_saved found saved, shownS] at this
  cases this

/-! ## Leaving the row -/

/-- Adapted from Proof/Sub/Kept/ChildArm.lean:121-128 (`not_on_of_all`). -/
theorem not_on_of_all {L : List Span} {pc : Nat}
    (ok : L.all (fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi))) = true)
    {h : List Edge} {ctx : ThreadContext} (ip : ctx.RIP.toNat = pc) :
    ¬ ∃ p ∈ L, onSpan h ctx p := by
  rintro ⟨p, mem, lo, hi, _⟩
  have := List.all_eq_true.mp ok p mem
  rw [ip] at lo hi
  simp [lo, hi] at this

/-- The row's `stay` clause after `e0`. -/
abbrev Stay (h0 : List Edge) (e0 : Edge) (rest : List Edge) : Prop :=
  ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
    ReleasePC.reached ctx'.RIP.toNat = true →
    ∃ p ∈ sleepRow.live ++ sleepRow.anchors, onSpan (h0 ++ e0 :: pre) ctx' p

/-- PID 1, holding its saved call at the end, never stands selected after `e0` at a reached PC off
the row. -/
theorem exit_off {h s w} (inv : Invariant installed h s w) (hidden : Control.scrubContext s = none)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (hEq : h = h0 ++ e0 :: rest)
    (stay : Stay h0 e0 rest) {B : List Edge} {y : Edge} {C : List Edge} (split : rest = B ++ y :: C)
    (sel : Control.selected y.after) {pc : Nat} (ip : y.after.RIP.toNat = pc)
    (reached : ReleasePC.reached pc = true)
    (off : (sleepRow.live ++ sleepRow.anchors).all
      (fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi))) = true) : False := by
  have whole : h = (h0 ++ e0 :: B) ++ y :: C := by rw [hEq, split]; simp
  obtain ⟨-, next⟩ := after_edge (whole ▸ inv.reached)
  rcases next with ⟨-, rfl⟩ | ⟨z, post, rfl, zb⟩
  · rw [Control.activeContext sel.1 sel.2] at hidden; cases hidden
  · have here : Here z.before (ThreadContext.capture y.after) := by rw [zb]; exact here_capture sel
    have on := stay (B ++ [y]) z post (by rw [split]; simp) _ here
      (by change ReleasePC.reached y.after.RIP.toNat = true; rw [ip]; exact reached)
    exact not_on_of_all off ip on

/-- `result_branch_of` when PID 1 ends hidden: the branch is taken. -/
theorem site_lands {h s w} (machine : MachineAlong h) (parts : PartsAlong h) (site : ResultSite)
    (inv : Invariant installed h s w) (hidden : Control.scrubContext s = none)
    {A L : List Edge} {ctx : ThreadContext} (split : h = A ++ L)
    (shown : Control.scrubContext (L.head?.elim s Edge.before) = some ctx)
    (atRet : ctx.RIP = site.ret) (top : [site.call] <+: callSites A) :
    ∃ B y C, L = B ++ y :: C ∧ y.before.RIP = site.test.next ∧ Control.selected y.after ∧
      y.after.RIP = (if site.take (ctx.get .rax) then site.target else site.fall) ∧
      site.test.Flags (ctx.get .rax) (StatusFlags.ofRFLAGS y.after.RFLAGS) := by
  rcases result_branch_along site machine parts inv split shown atRet top with
    ⟨c, vis⟩ | ⟨B, y, C, eq, pi, -, dest, selU, fl⟩
  · rw [hidden] at vis; cases vis
  · have own := own_pc (by rw [pi]; exact Option.some_ne_none _)
    rw [pi] at own
    exact ⟨B, y, C, eq, (Option.some.inj own).symm, selU, dest, fl⟩

/-- `site_lands` after the completion edge `x` of a PID-1 call. -/
theorem lands_after {h s w} (machine : MachineAlong h) (parts : PartsAlong h) (site : ResultSite)
    (inv : Invariant installed h s w) (hidden : Control.scrubContext s = none)
    {g : List Edge} {x : Edge} {post : List Edge} {ctx : ThreadContext}
    (split : h = g ++ x :: post) (shown : Control.scrubContext x.after = some ctx)
    (atRet : ctx.RIP = site.ret) (top : [site.call] <+: callSites g)
    (idle : parentInstruction x = none) :
    ∃ B y C, post = B ++ y :: C ∧ Control.selected y.after ∧
      y.after.RIP = if site.take (ctx.get .rax) then site.target else site.fall := by
  have split' : h = (g ++ [x]) ++ post := by rw [split]; simp
  have shown' : Control.scrubContext (post.head?.elim s Edge.before) = some ctx := by
    rw [head_after (split ▸ inv.reached)]; exact shown
  have top' : [site.call] <+: callSites (g ++ [x]) := by
    rw [callSites_idle (fun z m => by rw [List.mem_singleton.mp m]; exact idle)]; exact top
  obtain ⟨B, y, C, eq, -, selU, dest, -⟩ :=
    site_lands machine parts site inv hidden split' shown' atRet top'
  exact ⟨B, y, C, eq, selU, dest⟩

/-! ## The anchor -/

theorem anchor_of {h0 : List Edge} {e0 : Edge} (anch : sleepRow.Anchored h0 e0) :
    e0.before.RIP = 0x400216 ∧ [0x4037a5] <+: callSites h0 := by
  rcases anch with ⟨_, p, pm, lo, hi, chain⟩ | ⟨p, pm, _⟩
  · simp only [sleepRow, List.mem_singleton] at pm
    subst pm
    refine ⟨BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo), chain⟩
  · simp [sleepRow] at pm

/-! ## The fork's result -/

theorem fork_positive {h s w} (machine : MachineAlong h) (parts : PartsAlong h)
    (inv : Invariant installed h s w) (hidden : Control.scrubContext s = none)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (hEq : h = h0 ++ e0 :: rest)
    (stay : Stay h0 e0 rest) (sel0 : Control.selected e0.before) (ip0 : e0.before.RIP = 0x400216)
    (top0 : [0x4037a5] <+: callSites h0) :
    0 < ((ThreadContext.capture e0.before).get .rax).toInt := by
  have shown : Control.scrubContext ((e0 :: rest).head?.elim s Edge.before) =
      some (ThreadContext.capture e0.before) := Control.activeContext sel0.1 sel0.2
  obtain ⟨B, y, C, eq, yip, selU, dest, flags⟩ :=
    site_lands machine parts forkSite inv hidden hEq shown ip0 top0
  obtain ⟨B', rfl⟩ : ∃ B', B = e0 :: B' := by
    cases B with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj eq
      rw [ip0] at yip
      exact absurd yip (by decide)
    | cons b B' =>
      obtain ⟨rfl, -⟩ := List.cons.inj eq
      exact ⟨B', rfl⟩
  have restEq : rest = B' ++ y :: C := (List.cons.inj eq).2
  generalize hv : (ThreadContext.capture e0.before).get .rax = v at dest flags ⊢
  -- the `js`: a negative result leaves the row for 0x403a61
  have msbF : v.msb = false := by
    cases m : v.msb
    · rfl
    · exfalso
      have d : y.after.RIP = 0x403a61 := by
        rw [dest]; simp [forkSite, m, Br.target]
      exact exit_off inv hidden hEq stay restEq selU (by rw [d]) (by decide +kernel)
        (by decide +kernel)
  have dest' : y.after.RIP = 0x4037b3 := by rw [dest]; simp [forkSite, msbF, Br.fall]
  -- the `je` on the same flags: a zero result leaves the row for 0x404444
  have whole : h = (h0 ++ e0 :: B' ++ [y]) ++ C := by rw [hEq, restEq]; simp
  have nextY := (after_edge (show Reached installed ((h0 ++ e0 :: B') ++ y :: C) s by
    rw [← show h = (h0 ++ e0 :: B') ++ y :: C by rw [hEq, restEq]; simp]; exact inv.reached)).2
  rcases next_own_along machine inv C _ whole (shown_next nextY selU) with
    ⟨same, -⟩ | ⟨B4, y4, C4, eq4, sh4, own4, _⟩
  · rw [hidden] at same; cases same
  obtain ⟨i4, d4, sel4⟩ := own_selected own4
  have c4 := shown_capture sel4 sh4
  have split4 : h = ((h0 ++ e0 :: B' ++ [y]) ++ B4) ++ y4 :: C4 := by rw [whole, eq4]; simp
  obtain ⟨_, inv4⟩ := inv_split inv split4
  obtain ⟨step4, -⟩ := after_edge (split4 ▸ inv.reached)
  rw [d4] at step4
  have ip4 : y4.before.RIP = Br.forkZero.pc := by
    show y4.before.RIP = 0x4037b3
    rw [← dest']; exact (congrArg ThreadContext.RIP c4).symm
  have fl4 : y4.before.RFLAGS = y.after.RFLAGS := (congrArg ThreadContext.RFLAGS c4).symm
  obtain ⟨-, ext4, -, dest4⟩ := br_run .forkZero inv4 sel4 ip4 step4
  rw [fl4] at dest4
  have zf : (StatusFlags.ofRFLAGS y.after.RFLAGS).ZF = (v == 0) := flags.2
  have vne : (v == 0) = false := by
    cases z : (v == 0)
    · rfl
    · exfalso
      have d : y4.after.RIP = 0x404444 := by
        rw [dest4]; change (if (StatusFlags.ofRFLAGS y.after.RFLAGS).ZF = true then _ else _) = _
        rw [zf, z]; rfl
      exact exit_off inv hidden hEq stay (B := B' ++ y :: B4) (y := y4) (C := C4)
        (by rw [restEq, eq4]; simp) (selected_of_external ext4 sel4) (by rw [d])
        (by decide +kernel) (by decide +kernel)
  rw [BitVec.toInt_eq_toNat_of_msb msbF]
  have : v.toNat ≠ 0 := fun hz => by
    have : v = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
    simp [this] at vne
  omega

/-! ## The calls after the fork -/

theorem sys_on_row : Coverage.syscallRows.all (fun r => (sleepRow.live ++ sleepRow.anchors).all
    (fun p => !(decide (p.lo ≤ r.1) && decide (r.1 ≤ p.hi)) ||
      (r.1 == 0x400232 && r.2 == 3 &&
        (p.chain == [0x4037d9] || p.chain == [0x4037fd] || p.chain == [0x403821])) ||
      (r.1 == 0x400349 && r.2 == 230 && p.chain == [0x403849]))) = true := by
  decide +kernel

theorem sys_reached : Coverage.syscallRows.all (fun r => ReleasePC.reached r.1) = true := by
  decide +kernel

theorem issue_rip {entry : SyscallEntry} {pc : BitVec 64}
    (ret : entry.returnPoint.rip = BitVec.add pc 2) : (Pid1Prov.savedIssueContext entry).RIP = pc := by
  change BitVec.sub entry.returnPoint.rip 2 = pc
  rw [ret]
  show pc + 2 - 2 = pc
  exact BitVec.add_sub_cancel pc 2

/-- A call issued on the row is a close under one of its three CALLs or the sleep. -/
theorem issue_cases {g : List Edge} {entry : SyscallEntry} {pc : BitVec 64}
    (ret : entry.returnPoint.rip = BitVec.add pc 2)
    (row : (pc.toNat, (Engine.syscallNumber entry.context).toNat) ∈ Coverage.syscallRows)
    (on : ∃ p ∈ sleepRow.live ++ sleepRow.anchors, onSpan g (Pid1Prov.savedIssueContext entry) p) :
    (pc = 0x400232 ∧ (Engine.syscallNumber entry.context).toNat = 3 ∧
      ([0x4037d9] <+: callSites g ∨ [0x4037fd] <+: callSites g ∨ [0x403821] <+: callSites g)) ∨
    (pc = 0x400349 ∧ (Engine.syscallNumber entry.context).toNat = 230 ∧
      [0x403849] <+: callSites g) := by
  obtain ⟨p, pm, lo, hi, chain⟩ := on
  rw [issue_rip ret] at lo hi
  have k := List.all_eq_true.mp (List.all_eq_true.mp sys_on_row _ row) p pm
  simp only [lo, hi, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at k
  rcases k with ⟨⟨pc1, n3⟩, ch⟩ | ⟨⟨pc2, n230⟩, ch⟩
  · refine .inl ⟨BitVec.eq_of_toNat_eq pc1, n3, ?_⟩
    rcases ch with (c | c) | c <;> rw [c] at chain
    · exact .inl chain
    · exact .inr (.inl chain)
    · exact .inr (.inr chain)
  · exact .inr ⟨BitVec.eq_of_toNat_eq pc2, n230, ch ▸ chain⟩

/-- A close after the fork returns a non-negative result. -/
theorem close_nonneg {h s w} (machine : MachineAlong h) (parts : PartsAlong h) (site : ResultSite)
    (ret : site.ret = 0x400234) (take : ∀ v, site.take v = v.msb)
    (exitPc : site.target = 0x4057d3)
    (inv : Invariant installed h s w) (hidden : Control.scrubContext s = none)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (hEq : h = h0 ++ e0 :: rest)
    (stay : Stay h0 e0 rest) {pre x post} (split : rest = pre ++ x :: post) {ctx : ThreadContext}
    (shown : Control.scrubContext x.after = some ctx) (atRet : ctx.RIP = 0x400234)
    (top : [site.call] <+: callSites (h0 ++ e0 :: pre)) (idle : parentInstruction x = none) :
    0 ≤ (ctx.get .rax).toInt := by
  obtain ⟨B, y, C, eq, selU, dest⟩ := lands_after machine parts site inv hidden
    (g := h0 ++ e0 :: pre) (x := x) (post := post) (by rw [hEq, split]; simp) shown
    (by rw [ret]; exact atRet) top idle
  rw [take] at dest
  cases m : (ctx.get .rax).msb
  · exact BitVec.toInt_nonneg_of_msb_false m
  · exfalso
    simp only [m, ↓reduceIte, exitPc] at dest
    exact exit_off inv hidden hEq stay (B := pre ++ x :: B) (y := y) (C := C)
      (by rw [split, eq]; simp) selU (by rw [dest]) (by decide +kernel) (by decide +kernel)

/-- A sleep after the fork returns -4. -/
theorem sleep_eintr {h s w} (machine : MachineAlong h) (parts : PartsAlong h)
    (inv : Invariant installed h s w) (hidden : Control.scrubContext s = none)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (hEq : h = h0 ++ e0 :: rest)
    (stay : Stay h0 e0 rest) {pre x post} (split : rest = pre ++ x :: post) {ctx : ThreadContext}
    (shown : Control.scrubContext x.after = some ctx) (atRet : ctx.RIP = 0x40034b)
    (top : [0x403849] <+: callSites (h0 ++ e0 :: pre)) (idle : parentInstruction x = none) :
    (ctx.get .rax).toInt = -4 := by
  obtain ⟨B, y, C, eq, selU, dest⟩ := lands_after machine parts sleepSite inv hidden
    (g := h0 ++ e0 :: pre) (x := x) (post := post) (by rw [hEq, split]; simp) shown atRet top idle
  change y.after.RIP = if (ctx.get .rax == -4) then 0x40383f else 0x403854 at dest
  cases m : (ctx.get .rax == -4)
  · exfalso
    rw [m] at dest
    exact exit_off inv hidden hEq stay (B := pre ++ x :: B) (y := y) (C := C)
      (by rw [split, eq]; simp) selU (by rw [dest]) (by decide +kernel) (by decide +kernel)
  · rw [beq_iff_eq.mp m]; decide

/-- Every PID-1 call completed after `e0` keeps the session. -/
theorem rest_keep (user : UserCurrentAt) (handlers : Pid1HandlerPremises)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hidden : Control.scrubContext s = none)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (hEq : h = h0 ++ e0 :: rest)
    (stay : Stay h0 e0 rest) {pre x post} (split : rest = pre ++ x :: post) {c : Call}
    (cx : x.call = some c) (who : c.tid = pid1) : KeepCall c := by
  have whole : h = (h0 ++ e0 :: pre) ++ x :: post := by rw [hEq, split]; simp
  have machine : MachineAlong h := MachineAlong.of_src src
  have parts : PartsAlong h := PartsAlong.of_src src
  obtain ⟨wx, invx⟩ := inv_split inv whole
  have mix := machine whole
  obtain ⟨task, entry, found, saved, nrEq, result⟩ := call_entry cx who
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved with p | ⟨wait, p⟩
    · exact mix.pid1Ctx.pending found p
    · exact mix.pid1Ctx.blocked found p
  obtain ⟨pc, ret, regs, _⟩ := measured
  have carries : Coverage.Carries task.phase entry := by
    rcases saved with p | ⟨wait, p⟩
    · exact .inl p
    · exact .inr (.inl ⟨wait, p⟩)
  have here : Here x.before (Pid1Prov.savedIssueContext entry) := .inr ⟨task, entry, found, carries, rfl⟩
  have reached : ReleasePC.reached (Pid1Prov.savedIssueContext entry).RIP.toNat = true := by
    have r := List.all_eq_true.mp sys_reached _ regs.row
    rw [issue_rip ret]; exact r
  have on := stay pre x post split _ here reached
  have stepx := (after_edge (whole ▸ inv.reached)).1
  have idle := idle_of_call cx
  obtain ⟨wa, invA⟩ := inv_after inv whole
  have visible : ∀ n, c.result = some n → ∃ ctx, Control.scrubContext x.after = some ctx ∧
      ctx.RIP = entry.returnPoint.rip ∧ (ctx.get .rax).toInt = n := fun n res =>
    completed_visible handlers invx mix stepx cx found saved result res
      (user invA (src_after inv.reached src whole))
  rcases issue_cases ret regs.row on with ⟨pc1, n3, chain⟩ | ⟨pc2, n230, chain⟩
  · refine .inl ⟨nrEq.trans n3, fun n res => ?_⟩
    obtain ⟨ctx, shown, rip, val⟩ := visible n res
    have atRet : ctx.RIP = 0x400234 := by rw [rip, ret, pc1]; rfl
    rw [← val]
    rcases chain with ch | ch | ch
    · exact close_nonneg machine parts close1Site rfl (fun _ => rfl) rfl inv hidden hEq stay split
        shown atRet ch idle
    · exact close_nonneg machine parts close2Site rfl (fun _ => rfl) rfl inv hidden hEq stay split
        shown atRet ch idle
    · exact close_nonneg machine parts close3Site rfl (fun _ => rfl) rfl inv hidden hEq stay split
        shown atRet ch idle
  · refine .inr ⟨nrEq.trans n230, fun n res => ?_⟩
    obtain ⟨ctx, shown, rip, val⟩ := visible n res
    have atRet : ctx.RIP = 0x40034b := by rw [rip, ret, pc2]; rfl
    rw [← val]
    exact sleep_eintr machine parts inv hidden hEq stay split shown atRet chain idle

/-! ## `SleepWindow` -/

/-- The code half of `SleepWindow` at a state with source facts, with the main-proof facts as
parameters. -/
theorem sleepWindow_at (user : UserCurrentAt) (handlers : Pid1HandlerPremises)
    (caller : SleepCallerAt) (reply : ForkReplyBeforeAt) : SleepWindowAt := by
  intro h s w task entry inv src saved
  have hidden : Control.scrubContext s = none := hidden_of_saved saved.found saved.saved
  have machine : MachineAlong h := MachineAlong.of_src src
  have parts : PartsAlong h := PartsAlong.of_src src
  have mi := src.machine
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved.saved with p | ⟨wait, p⟩
    · exact mi.pid1Ctx.pending saved.found p
    · exact mi.pid1Ctx.blocked saved.found p
  obtain ⟨pc, ret, regs, _⟩ := measured
  have pcEq : pc = 0x400349 := BitVec.eq_of_toNat_eq (by
    have := (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 230 → x.1 = 0x400349) _
      regs.row saved.number
    simpa using this)
  have carries : Coverage.Carries task.phase entry := by
    rcases saved.saved with p | ⟨wait, p⟩
    · exact .inl p
    · exact .inr (.inl ⟨wait, p⟩)
  have here : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨task, entry, saved.found, carries, rfl⟩
  have ripS : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349 := by
    rw [issue_rip ret, pcEq]; rfl
  have on : ∃ p ∈ sleepRow.live, onSpan h (Pid1Prov.savedIssueContext entry) p :=
    ⟨⟨0x400330, 0x40034b, [0x403849]⟩, by simp [sleepRow],
      by show 0x400330 ≤ _; rw [ripS]; decide, by show _ ≤ 0x40034b; rw [ripS]; decide,
      caller inv src saved⟩
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, -, -, stay, -⟩ :=
    sleepRow_holds_src inv src _ here on
  obtain ⟨ip0, top0⟩ := anchor_of anch
  obtain ⟨pre, F, mid, c, split0, cF, tid, nr, res, quiet⟩ := fork_arrival reply inv0 (src_prefix src hEq) sel0 ip0
  have pos := fork_positive machine parts inv hidden hEq stay sel0 ip0 top0
  refine ⟨pre, F, mid ++ e0 :: rest, c, _, by rw [hEq, split0]; simp, cF, tid, nr, res, pos, ?_⟩
  intro x m c' cx who
  rcases List.mem_append.mp m with mm | mr
  · exact absurd who (quiet x mm c' cx)
  · rcases List.mem_cons.mp mr with rfl | mrest
    · rw [call_none_run dec] at cx; cases cx
    · obtain ⟨pre', post', split⟩ := List.append_of_mem mrest
      exact rest_keep user handlers inv src hidden hEq stay split cx who

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
