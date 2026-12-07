import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitReap
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov Kept
open Pid1OpenSites.Launch (headerAt Prepare)

set_option maxRecDepth 65536

private def markerPCs : List Nat :=
  ReleasePC.failHeaders ++ [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document,
    ReleasePC.load, ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd,
    ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal,
    ReleasePC.replyAES, ReleasePC.launchReturn, ReleasePC.cleanup, ReleasePC.overflowCleanup]

private theorem classify_header {s : KernelState} {x : Site} (mark : enterSite s = some x) :
    Control.selected s ∧ s.RIP.toNat ∈ markerPCs := by
  have sel : s.external.current = some pid1 := by
    apply Classical.byContradiction
    intro other
    simp [enterSite, other] at mark
  have usr : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction
    intro other
    simp [enterSite, sel, other] at mark
  refine ⟨⟨sel, usr⟩, ?_⟩
  simp only [enterSite, sel, usr, bne_self_eq_false, Bool.not_true, Bool.false_or, Bool.false_eq_true,
    ite_false] at mark
  generalize s.RIP.toNat = n at mark ⊢
  split at mark
  · exact List.mem_append_left _ ‹_›
  · split at mark <;> first | decide +kernel | cases mark

private theorem in_fork_header {s : KernelState} (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x4037a5) : enterSite s = some .launch := by
  simp [enterSite, sel.1, sel.2, pc, ReleasePC.failHeaders]

private def forkWrapper : Row where
  anchors := [Span.at 0x4037a5]
  live := [⟨0x400200,0x400216,[0x4037a5]⟩]

private theorem wrapper_closed : forkWrapper.closed = true := by kept_closed forkWrapper

private theorem fold_fixed {α β} (step : α → β → α) (start : α) (xs : List β)
    (keep : ∀ x ∈ xs, step start x = start) : xs.foldl step start = start := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, keep x List.mem_cons_self]
    exact ih (fun y hy => keep y (List.mem_cons_of_mem _ hy))

/-- At the return from fork, recover the preceding user-mode CALL and its
header from the wrapper row. The intervening saved syscall carries no header. -/
theorem fork_return_header {h s w d u es v c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (after : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (facts : SourceFacts (h ++ [⟨s,d,u,es⟩]) u) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 57) :
    siteAt (h ++ [⟨s,d,u,es⟩]) u = .launch ∧ headerAt (h ++ [⟨s,d,u,es⟩]) u = some 0x4037a5 := by
  obtain ⟨sel, ret⟩ := fork_return_position inv src step call who nr
  obtain ⟨sp, mem, lo, hi, stack⟩ := forkWait_born inv src after facts step call who nr _ (here_capture sel)
  change sp.lo ≤ u.RIP.toNat at lo
  change u.RIP.toNat ≤ sp.hi at hi
  rw [ret] at lo hi
  have chain : ∀ p ∈ forkWaitSpans, p.lo ≤ 0x400216 → 0x400216 ≤ p.hi → p.chain = [0x4037a5] := by decide
  rw [chain sp mem lo hi] at stack
  have holds := forkWrapper.holds_regs_src wrapper_closed (by simp [forkWrapper]) rfl
    (by simp [forkWrapper]) after facts
  obtain ⟨pre, anchor, _, tail, _, eq, _, _, on, anch, _, _, window, _⟩ :=
    holds _ (here_capture sel) ⟨⟨0x400200,0x400216,[0x4037a5]⟩, by decide,
      by change 0x400200 ≤ u.RIP.toNat; rw [ret]; decide,
      by change u.RIP.toNat ≤ 0x400216; exact Nat.le_of_eq ret, stack⟩
  have anchorPC : anchor.before.RIP.toNat = 0x4037a5 := by
    rcases anch with ⟨_, p, hp, lb, ub, _⟩ | ⟨p, bad, _⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact Nat.le_antisymm ub lb
    · cases bad
  have first := in_fork_header on anchorPC
  have later : ∀ x ∈ tail, ∀ site, enterSite x.before = some site → site = .launch ∧ x.before.RIP = 0x4037a5 := by
    intro x mem site mark
    obtain ⟨front, suffix, cut⟩ := List.append_of_mem mem
    obtain ⟨sel', mem'⟩ := classify_header mark
    have reached : ∀ k ∈ markerPCs, ReleasePC.reached k = true := by decide
    obtain ⟨p, hp, lb, ub, _⟩ := window front x suffix cut _ (here_capture sel') (reached _ mem')
    have checked : ∀ p ∈ forkWrapper.live ++ forkWrapper.anchors, ∀ k ∈ markerPCs,
        p.lo ≤ k → k ≤ p.hi → k = 0x4037a5 := by decide
    have ip := checked _ hp _ mem' lb ub
    exact ⟨Option.some.inj (mark.symm.trans (in_fork_header sel' ip)), BitVec.eq_of_toNat_eq ip⟩
  have off : enterSite u = none := by
    cases mark : enterSite u with
    | none => rfl
    | some site =>
      have m := (classify_header mark).2
      rw [ret] at m
      exact (show 0x400216 ∉ markerPCs by decide) m |>.elim
  rw [eq]
  constructor
  · simp only [siteAt, off, Option.getD_none, List.foldl_append, List.foldl_cons, first, Option.getD_some]
    apply fold_fixed
    intro x hx
    cases mark : enterSite x.before with
    | none => rfl
    | some site => exact (later x hx _ mark).1
  · have ip : anchor.before.RIP = 0x4037a5 := BitVec.eq_of_toNat_eq anchorPC
    simp only [headerAt, off, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.foldl_append, List.foldl_cons, first, Option.isSome_some, ↓reduceIte, ip]
    apply fold_fixed
    intro x hx
    cases mark : enterSite x.before with
    | none => rfl
    | some site => exact congrArg some (later x hx _ mark).2

/-- The fork header remains the last header while its child has a task. -/
theorem liveChild_header (cleanup : CleanupNonzeroBranch) {h s w tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (out : outstandingChild h = some tid)
    (has : s.external.task? tid = some t) : siteAt h s = .launch ∧ headerAt h s = some 0x4037a5 := by
  apply liveChild_induction (fun g z _ => siteAt g z = .launch ∧ headerAt g z = some 0x4037a5) _ _ inv src out has
  · intro h s w u v d es c tid t prior before after facts step call who nr _ _
    exact fork_return_header prior before after facts step call who nr
  · intro h s w u v d es tid t t' prior before after facts step was had now alive old
    have off : enterSite u = none := by
      cases mark : enterSite u with
      | none => rfl
      | some site =>
        obtain ⟨sel, ip⟩ := classify_header mark
        obtain ⟨p, mem, lo, hi, _⟩ := forkWaitState_of_boundaries cleanup waitReapBoundary after facts now alive
          _ (here_capture sel)
        have clear : ∀ p ∈ forkWaitSpans, ∀ k ∈ markerPCs, ¬ (p.lo ≤ k ∧ k ≤ p.hi) := by decide
        exact (clear _ mem _ ip ⟨lo,hi⟩).elim
    simpa [siteAt, headerAt, List.foldl_append, off] using old

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
