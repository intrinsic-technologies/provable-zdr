import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameArchive
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunArrivals
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Sub.ChildExecPath CallSetup

/-- The physical state at a running reporter instruction, indexed by its fork's channels. -/
structure ReporterFrame (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop where
  memory : ForkMemory s tid
  cpu : ChildProcessor s tid
  stack : stackPtr s = setupSp s.RIP.toNat
  saved : SavedOperands s tid p
  status : s.RIP.toNat ∈ statusLoadPredecessors →
    (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd)

/-- Remaining physical reporter frames beyond the verified failed-dup marker prefix. -/
def ReporterWalkFrame (h : List Edge) (s : KernelState) : Prop :=
  ∀ {tid pre f tail p j}, tid ≠ pid1 → KernelData.UserExecution s.external tid →
    childExecutable s tid ≠ some 4 → h = pre ++ f :: tail → Birth pre f tid p →
    (∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid) →
    Walk rules tid p f.after tail (.reporter j) s → ¬ MarkerPrefix tid h s → ReporterFrame s tid p

/-- Supply run operands from the walk of the selected incarnation. Terminal walks cannot
own the running pre-exec task. -/
theorem preExecRunOperands_of_walks {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (setup : ∀ {tid pre f tail p j}, tid ≠ pid1 → h = pre ++ f :: tail → Birth pre f tid p →
      (∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid) →
      Walk rules tid p f.after tail (.setup j) s → Outside s tid ∨ SetupFrame s tid p)
    (reporter : ReporterWalkFrame h s) : PreExecRunOperands h s := by
  intro tid other owner gate
  have hit := TaskAt.lookup owner.toTaskAt
  obtain ⟨pre, f, tail, p, ph, cut, birth, live, walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other hit
  cases ph with
  | setup j =>
    rcases setup other cut birth live walk with outside | frame
    · exact PathState.setup_run_operands owner gate cut birth live walk (.inl outside)
    obtain ⟨base, word⟩ := frame.session _ (resume_live owner)
    exact PathState.setup_run_operands owner gate cut birth live walk
      (.inr ⟨frame.path, base, word, frame.saved.dupNumber, frame.saved.serviceNumbers⟩)
  | reporter j =>
    by_cases prefix_ : MarkerPrefix tid h s
    · have archive : ForkSources h := by
        intro pre e tail cut
        obtain ⟨mi, fields⟩ := (src.past cut).1
        exact ⟨mi, fields.prefixRest.bssValid, fields.pendingFork, fields.childTrack, fields.transfers⟩
      obtain ⟨image, ready, operands⟩ := prefix_.operands other inv archive owner {}
      exact ⟨image, fun _ => ReadyToStepAt.of_inputs ready, operands⟩
    have frame := reporter other owner gate cut birth live walk prefix_
    exact ⟨(frame.memory _ hit).1, frame.cpu.ready owner, pre, f, tail, p, .reporter j, cut, birth, live, walk,
      reporter_run_facts walk.last owner frame.memory (frame.cpu.cpu _ hit).2 frame.stack frame.saved frame.status⟩
  | engine => exact (gate walk.last.2).elim
  | retired => cases walk.last.2.symm.trans hit
  | engineExit | reporterExit | loaderDeath | killed => cases walk.last.2.symm.trans (resume_live owner)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
