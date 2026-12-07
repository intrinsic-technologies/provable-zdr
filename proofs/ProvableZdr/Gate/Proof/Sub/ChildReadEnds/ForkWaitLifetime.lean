import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitStep
import ProvableZdr.Gate.Contracts.CallSetup.ForkAnswer
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def forkCaller (r : Nat × Flow) : Bool :=
  match r.2 with
  | .call t _ => t != 0x400200 || r.1 == 0x4037a5
  | _ => true

private theorem fork_callers : successors.all forkCaller = true := by decide +kernel

/-- A recorded PID-1 fork can complete only at the measured wrapper return. -/
theorem fork_return_position {h s w d u es c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 57) :
    Control.selected u ∧ u.RIP.toNat = 0x400216 := by
  rcases fork_observation_origin call who nr with ⟨a, dec, ref, pending, num⟩ |
      ⟨_, task, entry, wait, _, found, ph, num⟩
  · change d = .reply a at dec
    subst d
    have raw : Engine.syscallNumber ref.entry.context = 57 := BitVec.eq_of_toNat_eq num
    have quiet := src.extra.prefixRest.noNotify pid1 ref.task (Option.get_mem ref.present)
    obtain ⟨sel, rip, _, _⟩ := fork_reply_frames inv pending raw quiet step
    obtain ⟨found, ph, _⟩ := Contracts.Attempt.ref_task ref
    obtain ⟨pc, ret, regs, _, _⟩ := src.machine.pid1Ctx.pending found ph
    have forkRow : ∀ r ∈ Coverage.syscallRows, r.2 = 57 → r.1 = 0x400214 := by decide
    have eqPc := forkRow _ regs.row num
    have pcAt : pc = (0x400214 : BitVec 64) := BitVec.eq_of_toNat_eq eqPc
    exact ⟨sel, by rw [rip, ret, pcAt]; decide⟩
  · exact (src.machine.pid1Ctx.blocked_number found ph num).elim

/-- The parent returns from the unique measured fork instruction with the
launch CALL on top of its stack, including when fork returns an error. -/
theorem forkWait_born {h s w d u es v c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (inv' : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (src' : SourceFacts (h ++ [⟨s,d,u,es⟩]) u)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) : ForkWaitState (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨sel, after⟩ := fork_return_position inv src step call who nr
  intro ctx here
  obtain rfl := here_selected sel here
  have seen : ReleasePC.reached u.RIP.toNat = true := by rw [after]; decide
  have parts := parts_of_src src'
  have past := @past_of_src _ _ src'
  cases stack : callStack (h ++ [⟨s,d,u,es⟩]) with
  | nil =>
    have top := (fnTop_of_parts inv' parts past).top _ (here_capture sel) seen
    change FnAt _ (fnOf u.RIP.toNat) at top
    rw [stack, after] at top
    exact (show ¬ (fnOf 0x400216 ∈ rootFns) by decide) top |>.elim
  | cons f tail =>
    have row := selected_top_frame_flow inv' parts past sel seen stack
    rw [after] at row
    have ok := List.all_eq_true.mp fork_callers _ row
    have caller : Pid1Stack.callPC f = 0x4037a5 := by
      simpa only [forkCaller, show fnOf 0x400216 = 0x400200 by decide, bne_self_eq_false,
        Bool.false_or, beq_iff_eq] using ok
    refine ⟨Span.at 0x400216 [0x4037a5], by decide, ?_, ?_, ?_⟩
    · exact Nat.le_of_eq after.symm
    · exact Nat.le_of_eq after
    · change [0x4037a5] <+: _
      rw [callSites_of stack, List.map_cons, caller]
      exact (List.prefix_cons_inj _).mpr List.nil_prefix


/-- A live child rules out the taken zero-slot branch in request cleanup. -/
def CleanupNonzeroBranch : Prop :=
  ∀ {h s w tid t i u es}, Invariant installed h s w → SourceFacts h s →
    outstandingChild h = some tid → s.external.task? tid = some t →
    Control.selected s → s.RIP.toNat = 0x400415 → Engine.step P s (.run i) = .next u es →
    u.RIP.toNat ≠ 0x40045d

/-- The tracked child has no task after PID 1 returns from wait4. -/
def WaitReapBoundary : Prop :=
  ∀ {h s w tid d u es ctx}, Invariant installed h s w → SourceFacts h s →
    outstandingChild h = some tid → Engine.step P s d = .next u es →
    WaitReturned s u ctx → u.external.task? tid = none

/-- Advance the region using the actual JE decision at this cut. -/
theorem forkWait_step_of_guard (reap : WaitReapBoundary)
    {h s w tid d u es t' v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (inv' : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (step : Engine.step P s d = .next u es)
    (was : outstandingChild h = some tid)
    (guard : ∀ i, d = .run i → Control.selected s → s.RIP.toNat = 0x400415 → u.RIP.toNat ≠ 0x40045d)
    (now : outstandingChild (h ++ [⟨s,d,u,es⟩]) = some tid) (has : u.external.task? tid = some t')
    (old : ForkWaitState h s) : ForkWaitState (h ++ [⟨s,d,u,es⟩]) u := by
  intro ctx here
  rcases forkWait_step inv src old step here with pos | ⟨pc, exit_, own | returned⟩
  · exact pos
  · obtain ⟨i, rfl, sel, rfl, sel', notRet⟩ := own
    obtain rfl := here_selected sel' here
    change (s.RIP.toNat, u.RIP.toNat) ∈ forkWaitExits at exit_
    have window := inv'.endpoint.refined.lifetime.parent tid now sel'.1 sel'.2
    simp only [forkWaitExits, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at exit_
    rcases exit_ with ⟨_, dst⟩ | ⟨_, dst⟩ | ⟨from_, dst⟩ | ⟨_, dst⟩
    · rw [dst] at window; exact (show ¬ChildWindow 0x403a61 by decide) window |>.elim
    · rw [dst] at window; exact (show ¬ChildWindow 0x404444 by decide) window |>.elim
    · exact (guard i rfl sel from_ dst).elim
    · exact (notRet dst).elim
  · rw [reap inv src was step returned] at has; contradiction

/-- Read the physical window at its last edge. If the preceding edge created
the task, the fork handler supplies its row. Otherwise absence at that
preceding endpoint persists by the carried child lifetime. -/
private theorem task_before_nonfork {h s w d u es v tid t}
    (prior : Invariant installed h s w) (before : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (was : outstandingChild h = some tid) (now : outstandingChild (h ++ [⟨s,d,u,es⟩]) = some tid)
    (has : u.external.task? tid = some t)
    (noFork : ∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 →
      c.result = some n → False) : ∃ child, s.external.task? tid = some child := by
  cases reach : prior.reached with
  | boot => cases was
  | @snoc g z a s events _ prevStep =>
    let y : Edge := ⟨z,a,s,events⟩
    let last : Edge := ⟨s,d,u,es⟩
    obtain ⟨v0, inv0⟩ := prior.prefix g.length y (by simp [y])
    have h0 : Invariant installed g z v0 := by simpa [y] using inv0
    have src0 := SourceFacts.last (e := y) before
    by_cases positive : ∃ c n, y.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some n ∧ 0 < n
    · obtain ⟨⟨owner,number,args,result⟩, n, recorded, rfl, rfl, rfl, pos⟩ := positive
      rw [outstandingChild_snoc] at was
      change childAfter (outstandingChild g) y = some tid at was
      have id : (⟨n.toNat⟩ : Tid) = tid := Option.some.inj (by simpa [childAfter, recorded, pos] using was)
      have obs : y.call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩ := by
        rw [← id]
        simpa [Int.toNat_of_nonneg (Int.le_of_lt pos)] using recorded
      rcases fork_observation_origin obs rfl rfl with ⟨ans, dec, ref, pending, nr⟩ |
          ⟨_, task, entry, wait, _, found, ph, nr⟩
      · change a = .reply ans at dec
        subst a
        obtain ⟨child, _, _, hit, _⟩ := (Extra.ChildTrack.forkCopies_quiet_of_reply h0 src0.machine
          pending (BitVec.eq_of_toNat_eq nr) prevStep obs).1.tables
        exact ⟨child, hit⟩
      · exact (src0.machine.pid1Ctx.blocked_number found ph nr).elim
    · have safe : ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → n ≤ 0 :=
        fun c n rec who nr res => Int.le_of_not_gt (fun pos => positive ⟨c,n,rec,who,nr,res,pos⟩)
      have earlier := (privconst% ProvableZdr.Gate.Proof.ChildLifetime ProvableZdr.Gate.Proof.childAfter_kept)
        ((outstandingChild_snoc g y).symm.trans was) safe
      cases t0 : s.external.task? tid with
      | some child => exact ⟨child, rfl⟩
      | none =>
        have gone := after.endpoint.refined.lifetime.gone tid g.length y now (by simp [y, List.append_assoc])
          (by simpa [y, List.append_assoc] using earlier) t0 (by
            intro x mem c n call who nr res
            change x ∈ ((g ++ [y]) ++ [last]).drop g.length at mem
            simp only [List.append_assoc, List.singleton_append, List.drop_left, List.mem_cons,
              List.mem_nil_iff, or_false] at mem
            rcases mem with rfl | rfl
            · exact safe _ _ call who nr res
            · exact (noFork _ _ call who nr res).elim)
        rw [gone] at has; contradiction

/-- Induction from the last fork. The successor case supplies a physical task
at each end of the edge and the archived source facts at both cuts. -/
theorem liveChild_induction (X : List Edge → KernelState → Tid → Prop)
    (born : ∀ {h s w u v d es c tid t}, Invariant installed h s w → SourceFacts h s →
      Invariant installed (h ++ [⟨s,d,u,es⟩]) u v → SourceFacts (h ++ [⟨s,d,u,es⟩]) u →
      Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
      c.tid = pid1 → c.nr = 57 → outstandingChild (h ++ [⟨s,d,u,es⟩]) = some tid →
      u.external.task? tid = some t → X (h ++ [⟨s,d,u,es⟩]) u tid)
    (advance : ∀ {h s w u v d es tid t t'}, Invariant installed h s w → SourceFacts h s →
      Invariant installed (h ++ [⟨s,d,u,es⟩]) u v → SourceFacts (h ++ [⟨s,d,u,es⟩]) u →
      Engine.step P s d = .next u es → outstandingChild h = some tid → s.external.task? tid = some t →
      outstandingChild (h ++ [⟨s,d,u,es⟩]) = some tid → u.external.task? tid = some t' →
      X h s tid → X (h ++ [⟨s,d,u,es⟩]) u tid)
    {h s w tid t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (out : outstandingChild h = some tid) (live : s.external.task? tid = some t) : X h s tid := by
  suffices ∀ {g z}, Reached installed g z → ∀ {v tid t}, Invariant installed g z v →
      SourceFacts g z → outstandingChild g = some tid → z.external.task? tid = some t →
      X g z tid from this inv.reached inv src out live
  intro g z reach
  induction reach with
  | boot => intro _ _ _ _ _ impossible; cases impossible
  | @snoc pre state d u es _ step ih =>
    intro v tid t inv' src' now has
    let e : Edge := ⟨state,d,u,es⟩
    obtain ⟨w0, arch⟩ := inv'.prefix pre.length e (by simp [e])
    have prior : Invariant installed pre state w0 := by simpa [e] using arch
    have src0 := SourceFacts.last (e := e) src'
    by_cases fork : ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some n
    · obtain ⟨c, _, call, who, nr, _⟩ := fork
      exact born prior src0 inv' src' step call who nr now has
    · have nf : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False :=
        fun c n call who nr res => fork ⟨c, n, call, who, nr, res⟩
      have sourceOut := (privconst% ProvableZdr.Gate.Proof.ChildLifetime ProvableZdr.Gate.Proof.childAfter_kept)
        ((outstandingChild_snoc pre e).symm.trans now) (fun c n rec who nr res => (nf c n rec who nr res).elim)
      obtain ⟨t0, had⟩ := task_before_nonfork prior src0 inv' sourceOut now has nf
      exact advance prior src0 inv' src' step sourceOut had now has
        (ih prior src0 sourceOut had)

/-- Carry the two regions from the fork reply for as long as its child has
a physical task. -/
theorem forkWaitState_of_boundaries (cleanup : CleanupNonzeroBranch) (reap : WaitReapBoundary)
    {h s w tid t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (out : outstandingChild h = some tid) (live : s.external.task? tid = some t) :
    ForkWaitState h s :=
  liveChild_induction (fun g z _ => ForkWaitState g z)
    (fun prior before after facts step call who nr _ _ => forkWait_born prior before after facts step call who nr)
    (fun prior src0 after _ step was had now has old =>
      forkWait_step_of_guard reap prior src0 after step was
        (fun _ dec sel atPC => cleanup prior src0 was had sel atPC (dec ▸ step)) now has old) inv src out live

theorem liveChildIssueSites_of_boundaries (cleanup : CleanupNonzeroBranch) (reap : WaitReapBoundary) :
    LiveChildIssueSites := by
  intro h s w tid t inv src out live sel
  exact forkWait_noEarly (forkWaitState_of_boundaries cleanup reap inv src out live _ (here_capture sel))

theorem pid1ChildWaits_of_boundaries (cleanup : CleanupNonzeroBranch) (reap : WaitReapBoundary) :
    Pid1ChildWaits :=
  pid1ChildWaits_of_blockedPC (liveChildBlockedPC_of_issueSites (liveChildIssueSites_of_boundaries cleanup reap))

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
