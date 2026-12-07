import ProvableZdr.Gate.Proof.Sub.PreExec.Cases
import ProvableZdr.Gate.Proof.Sub.PreExec.Reporter
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath CallSetup

/-- The three physical fields still needed on a selected reporter walk after the
already measured marker prefix. The return word and the status load are in the held row. -/
def ReporterPhysical (h : List Edge) (s : KernelState) : Prop :=
  ∀ {tid pre f tail p j}, tid ≠ pid1 → KernelData.UserExecution s.external tid →
    childExecutable s tid ≠ some 4 → h = pre ++ f :: tail → Birth pre f tid p →
    (∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid) →
    Walk rules tid p f.after tail (.reporter j) s → ¬ MarkerPrefix tid h s →
    ForkMemory s tid ∧ ChildProcessor s tid ∧ (s.RIP.toNat ∈ failPcs → s.regValue .rsp = 0x4479d0)

theorem reporter_case {h s w i} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (physical : ReporterPhysical h s) : RunCase .reporter h s i := by
  intro tid pre f tail p j other owner gate cut birth live walk
  obtain ⟨⟨_, before⟩, facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  by_cases prefix_ : MarkerPrefix tid h s
  · have archive : ForkSources h := by
      intro pre e rest split
      obtain ⟨mi, fields⟩ := (src.past split).1
      exact ⟨mi, fields.prefixRest.bssValid, fields.pendingFork, fields.childTrack, fields.transfers⟩
    obtain ⟨image, ready, operands⟩ := prefix_.operands other inv archive owner i
    obtain ⟨u, _, ran, _⟩ := prepared_run inv src.prefixMachine owner (user_execution_lookup owner)
      gate image ready operands
    exact ⟨u, _, ran⟩
  · obtain ⟨mem, cpu, body⟩ := physical other owner gate cut birth live walk prefix_
    exact reporter_runs walk.last (birth.statusFd_bounds before facts.machine (last_segment (cut ▸ inv.reached)).1).2
      owner mem cpu body i

end ProvableZdr.Gate.Proof.Sub.PreExec
