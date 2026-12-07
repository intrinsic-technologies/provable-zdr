import ProvableZdr.Gate.Proof.Sub.KfProvenance.WriterBirth
import ProvableZdr.Gate.Proof.Sub.KfProvenance.WriterSlots
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ClosedWriter
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageStep
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ReadEndsLedger
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserProofs HandlerWalks
open Extra.KernelStop.Pid1SocketFiles

/-- Every prefix inside an active attempt before its clock sample has a childless process domain. -/
private theorem domain_before_clock {h s w i q} (inv : Invariant installed h s w)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (time : q.t = none) {k t v} (atPrefix : Invariant installed (h.take k) t v)
    (begun : q.beginAt < k) (bound : k ≤ h.length) : ProcessDomain t.external none := by
  have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q row).2 active
  obtain ⟨act,earlier,atEarlier,_⟩ := (Launch.attempt_birth_and_active installed h inv.endpoint.monitor
    (fun n lt => Launch.send82Quiet_of_invariant inv n (Nat.le_of_lt lt)) row).2.2.2 k begun bound
    (by rw [finish]; simp)
  have noChild : earlier.child = none := by
    cases ch : earlier.child with
    | none => rfl
    | some tid =>
      obtain ⟨last,atLast,keep⟩ := Contracts.Reply.child_keep (Contracts.Reply.steps_mono h bound)
        atEarlier (by rw [ch]; rfl)
      rw [Contracts.Reply.monK_all] at atLast
      cases Option.some.inj (row.symm.trans atLast)
      have clock := ((Contracts.Attempt.closeAt_monitor installed (history h)).wit i q row).clock
        (by rw [keep,ch]; rfl)
      simp [time] at clock
  have childless : outstandingChild (h.take k) = none := by
    rw [Launch.outstandingChild_eq_active installed _ atPrefix.endpoint.monitor]
    simp [Launch.activeChild,act,atEarlier,noChild]
  exact childless ▸ atPrefix.endpoint.refined.lifetime.domain

/-- A single Gate.step with childless endpoints cannot duplicate a pipe writer's descriptor. -/
private theorem sole_childless_step {h s w d u es p} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (dom : ProcessDomain s.external none) (dst : ProcessDomain u.external none)
    (step : Engine.step P s d = .next u es) (allowed : ∀ c, (Edge.mk s d u es).call = some c →
      permittedCall installed ⟨s,d,u,es⟩ c) (old : SoleWriter s.external p) : SoleWriter u.external p := by
  rcases writers_from_or_new_pipe inv src step allowed with keep | ⟨_,_,_,_,_,_,_,_,_,sole⟩
  · apply sole_of_storage (fun a b wa wb => old.one a b (keep a wa) (keep b wb))
    intro id writer
    exact BootStorage.step_childless inv src.machine src.extra.prefixRest.noStarting
      (storage_of_writer old (keep id writer)) dom dst step
  · exact sole

/-- Until the clock sample, the first recorded pipe still has at most one writable description,
held by at most one descriptor slot and absent from in-flight rights. -/
theorem sole_writer_before_clock (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w i q p} (inv : Invariant installed h s w) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (time : q.t = none)
    (first : q.pipes[0]? = some p) : SoleWriter s.external p := by
  obtain ⟨n,e,c,begin_,_,atN,seen,who,created⟩ :=
    ((Contracts.Attempt.closeAt_monitor installed (history h)).wit i q row).allocation p first
  obtain ⟨_,prior⟩ := inv.prefix n e atN
  obtain ⟨_,after⟩ := ChildReadEnds.invariant_after inv atN
  have birth := sole_writer_at_birth @sources prior (sources after).machine
    (reached_edge_step inv.reached (List.mem_of_getElem? atN)) seen who created
  apply ExecPipes.carry_to_end inv.reached (fun t => SoleWriter t.external p) atN birth
  intro k x later atK old
  obtain ⟨_,pre⟩ := inv.prefix k x atK
  obtain ⟨_,post⟩ := ChildReadEnds.invariant_after inv atK
  have lt := (List.getElem?_eq_some_iff.mp atK).1
  have dom := domain_before_clock inv active row time pre (by omega) (by omega)
  have dst := domain_before_clock inv active row time post (by omega) (by omega)
  have mem := List.mem_of_getElem? atK
  exact sole_childless_step pre (sources pre) dom dst (reached_edge_step inv.reached mem) (inv.edges x mem).permitted old

end ProvableZdr.Gate.Proof.Sub.KfProvenance
