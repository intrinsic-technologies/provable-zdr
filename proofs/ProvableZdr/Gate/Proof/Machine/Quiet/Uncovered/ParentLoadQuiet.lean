import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentCreatePending

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Sub.Kept Pid1Entries

/-- Before launch, a suffix without a PID-1 syscall completion preserves the
monitor session and produces no socket output, including across parked turns. -/
theorem quiet_suffix {h s w pre tail} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ tail) (early : ¬ Files.PostLaunch (monAt installed pre).session.phase)
    (noCall : ∀ x ∈ tail, ∀ c, x.call = some c → c.tid ≠ pid1) :
    (monAt installed h).session = (monAt installed pre).session ∧
    ∀ x ∈ tail, x.events.filterMap installed.vsock.output = [] := by
  suffices walk : ∀ (visited : List Edge) rest, tail = visited ++ rest →
      (monAt installed (pre ++ visited)).session = (monAt installed pre).session →
      (monAt installed h).session = (monAt installed pre).session ∧
        ∀ x ∈ rest, x.events.filterMap installed.vsock.output = [] from
    walk [] tail rfl (by simp)
  intro visited rest
  induction rest generalizing visited with
  | nil => intro eq same; exact ⟨by simpa [cut,eq] using same,by simp⟩
  | cons x xs ih =>
    intro whole same
    let g := pre ++ visited
    have split : h = g ++ x :: xs := by simp [cut,whole,g]
    obtain ⟨_,arch⟩ := Sub.Pid1FdSources.inv_at inv split
    have sf := src_prefix src split
    have empty : outstandingChild g = none := by
      cases seen : outstandingChild g with
      | none => rfl
      | some tid =>
        have late := Files.outstanding_post arch seen
        change (monAt installed g).session = _ at same
        exact (early (same ▸ late)).elim
    have st := Sub.Pid1FdSources.step_at inv split
    have one : (monAt installed (g ++ [x])).session = (monAt installed g).session ∧
        x.events.filterMap installed.vsock.output = [] := by
      obtain ⟨b,d,u,events⟩ := x
      by_cases own : ∃ i, d = .run i ∧ Control.selected b
      · obtain ⟨i,rfl,on⟩ := own
        have q := Launch.pid1_run_noEmission (h := g) sf.machine on.1 st
        have preserved := congrArg Monitor.session q.2.2.2.2
        exact ⟨preserved,q.1⟩
      · have none : (Edge.mk b d u events).call = none := by
          cases called : (Edge.mk b d u events).call with
          | none => rfl
          | some c => exact (noCall _ (whole ▸ List.mem_append_right visited List.mem_cons_self)
                c called (call_pid1 arch empty called)).elim
        have frame := idleFrame arch sf.machine empty st (fun j dj sel => own ⟨j,dj,sel⟩) none
        exact ⟨frame.session,frame.quiet⟩
    obtain ⟨last,rest⟩ := ih (visited ++ [x]) (by simp [whole]) (by simpa [g] using one.1.trans same)
    exact ⟨last,List.forall_mem_cons.mpr ⟨one.2,rest⟩⟩

/-- A saved visible context precludes a PID-1 completion on that edge. -/
theorem visible_no_call {x : Edge} {ctx} (visible : Control.scrubContext x.before = some ctx)
    (c : Call) (call : x.call = some c) : c.tid ≠ pid1 := by
  intro pid
  obtain ⟨t,en,hit,carried,_⟩ := carried_of_call call pid
  have hidden := Pid1Entries.hidden_of_carries hit carried
  rw [hidden] at visible
  cases visible

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
