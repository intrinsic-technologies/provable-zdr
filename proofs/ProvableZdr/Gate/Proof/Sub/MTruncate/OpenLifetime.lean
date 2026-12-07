import ProvableZdr.Gate.Proof.Sub.MTruncate.Gone
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A saved PID-1 open cannot run alongside the physical child named by the history. -/
def NoLiveOpen : Prop :=
  ∀ {h s w tid t}, Invariant installed h s w → SourceFacts h s →
    outstandingChild h = some tid → s.external.task? tid = some t →
    ∀ ref : KernelData.PendingSyscall s.external pid1, (Engine.syscallNumber ref.entry.context).toNat ≠ 2

private theorem open_preserves_child {h s w u es answers c tid} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (other : tid ≠ pid1) : u.external.task? tid = s.external.task? tid := by
  obtain ⟨r, dispatch, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call pid
  rw [nr] at dispatch
  obtain ⟨tasks, _, _, _, value, out⟩ := Files.open_dispatch_process_tables dispatch
  have quiet : (r.kernel.task? pid1).all (fun t => !t.signalPending) := by
    cases found : r.kernel.task? pid1 with
    | none => rfl
    | some t =>
      have old : s.external.task? pid1 = some t := by simpa only [KernelData.task?, tasks] using found
      simp [inv.endpoint.pid1Quiet.not_pending old]
  have different : compare pid1 tid ≠ .eq := fun eq => other (Std.LawfulEqCmp.eq_of_compare eq).symm
  simpa only [KernelData.task?, tasks] using (completeSyscall_signalQuiet_other out different quiet complete).2

/-- At a truncating open the child is already absent. The open preserves its task
entry and the terminal monitor rules out any later fork that could recreate it. -/
theorem truncateGone_of_noLiveOpen (exclude : NoLiveOpen) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : TruncateGone h s := by
  intro k e answers c tid hit reply call pid nr flags child
  obtain ⟨_, prior⟩ := inv.prefix k e hit
  have other : tid ≠ pid1 := by
    obtain ⟨lo, _⟩ := ChildFds.engine_fork_origin prior child
    intro eq
    have one : tid.val = 1 := congrArg Tid.val eq
    omega
  have cut : h = h.take k ++ e :: h.drop (k + 1) := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
    rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  have before := Kept.src_prefix src cut
  have absent : e.after.external.task? tid = none := by
    have step := reached_edge_step inv.reached (List.mem_of_getElem? hit)
    obtain ⟨s₀, d, u, es⟩ := e
    change d = .reply answers at reply
    subst d
    rw [open_preserves_child prior step call pid nr other]
    cases has : s₀.external.task? tid with
    | none => rfl
    | some t =>
      obtain ⟨actor, number, args, result⟩ := c
      change actor = pid1 at pid
      subst actor
      obtain ⟨ref, _, measured, _⟩ := Contracts.Attempt.call_reply rfl call
      exact (exclude prior before child has ref (measured.symm.trans nr)).elim
  have safe := truncate_no_later_fork inv hit call pid nr flags answers reply
  have whole : outstandingChild h = (h.drop k).foldl childAfter (outstandingChild (h.take k)) := by
    unfold outstandingChild
    rw [← List.foldl_append, List.take_append_drop]
  rcases fold_noFork (h.drop k) _ safe with same | gone
  · have last : outstandingChild h = some tid := by rw [whole, same, child]
    exact inv.endpoint.refined.lifetime.gone tid k e last hit child absent
      (fun y member c n rec who num result => (safe y member c n rec who num result).elim)
  · have empty : outstandingChild h = none := by rw [whole, gone]
    have domain : ProcessDomain s.external none := empty ▸ inv.endpoint.refined.lifetime.domain
    cases has : s.external.task? tid with
    | none => rfl
    | some t =>
      have bound := domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some has))
      exact nomatch bound.resolve_left other

end ProvableZdr.Gate.Proof.Sub.MTruncate
