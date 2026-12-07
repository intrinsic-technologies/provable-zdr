import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextSteps
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedSteps
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelFile

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

private theorem reply {q : FsContext → Prop} (catalog : RawRows q catalogRows)
    (others : RawRows q otherRows) (exitGroup : RawRows q [231]) {h s w u answers es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (facts : EdgeFacts installed ⟨s, .reply answers, u, es⟩) (old : All q s.external) :
    All q u.external := by
  cases KernelFrame.reply src.machine step with
  | syscall call r pending ran =>
    have cur := call.selected
    obtain ⟨c, hit⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
      simp [Edge.call, cur, pending]
    have nr : c.nr = (Engine.syscallNumber call.entry.context).toNat := by
      simp [Edge.call, cur, pending] at hit
      rw [← hit]
    have permitted := Quiet.permitted_mem (facts.permitted c hit)
    rw [nr] at permitted
    have cover : ∀ n ∈ Quiet.permittedNumbers,
        n ∈ catalogRows ∨ n ∈ otherRows ∨ n = 57 ∨ n ∈ [231] := by decide
    refine of_table_eq (q := q) (stored_table (show Stored r.kernel u.external by assumption)) ?_
    rcases cover _ permitted with member | member | fork | member
    · exact catalog call inv src pending member ran old
    · exact others call inv src pending member ran old
    · rw [show Engine.syscallNumber call.entry.context = 57 from BitVec.eq_of_toNat_eq fork] at ran
      exact old.forkDispatch cur ran
    · exact exitGroup call inv src pending member ran old
  | exit r current found phase ran done_ =>
    exact old.exitReply src.machine current found phase ran done_
  | start => exact old.start (by assumption) (by assumption)

/-- Carry the property from the initial context through each archived decision. -/
theorem all_of_rows {q : FsContext → Prop} (initial : q {umask := 0o022, currentDirectory := 0})
    (catalog : RawRows q catalogRows) (others : RawRows q otherRows)
    (exitGroup : RawRows q [231]) (retry : Retries q)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : All q s.external := by
  refine SourceFacts.carriedEdges (X := fun _ s => All q s.external)
    (fun _ loaded => All.boot initial loaded) ?_ inv src
  intro h s w d u es inv src old step facts
  cases d with
  | run => exact old.run src.machine step
  | reply => exact reply catalog others exitGroup inv src step facts old
  | resume => exact retry src.machine step old
  | schedule => exact old.schedule src.machine step
  | network => exact old.network step
  | trigger | externalPipeEnd | reapExternal => exact False.elim (KernelFrame.accepted src.machine step)

theorem pid1Umask_of_rows (catalog : RawRows DefaultMask catalogRows)
    (others : RawRows DefaultMask otherRows) (exitGroup : RawRows DefaultMask [231])
    (retry : Retries DefaultMask) : Pid1Umask :=
  fun inv src t fs _ found => all_of_rows (q := DefaultMask) rfl catalog others exitGroup retry inv src t.fsContext fs found

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
