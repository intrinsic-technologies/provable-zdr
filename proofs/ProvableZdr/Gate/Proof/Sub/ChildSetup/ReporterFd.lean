import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkStatusFd
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterWriteSource

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.ChildExecPath Sub.ChildSetup CallSetup

private theorem birth_fd {h s w pre f tail tid p} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p) : p.statusFd = 7 := by
  obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  exact statusFd_at_birth before facts birth (last_segment (cut ▸ inv.reached)).1

/-- The physical reporter row is for the current child, including when a numeric task ID was reused. -/
private theorem reporter_register {h s w tid r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (saved : taskResume? s tid = some r) (pc : r.pc ∈ reporterFdPcs) : (r.ctx.get .rdi).toNat = 7 := by
  obtain ⟨task,found⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
    ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) saved
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  cases ph with
  | setup j =>
    have before := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupKernelOperands
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.setup_before_reporter) walk.last saved
    exact (before.1 pc).elim
  | engine => exact (gate walk.last.2).elim
  | retired => exact (nomatch walk.last.2.symm.trans found)
  | killed | engineExit | loaderDeath | reporterExit => exact (nomatch walk.last.2.symm.trans saved)
  | reporter j =>
    rcases reporterState_of_walk inv src other cut birth live walk with outside | state
    · rcases outside task found with engine | ⟨work,exiting⟩
      · exact (gate engine).elim
      · simp [taskResume?,found,exiting] at saved
    · exact (state.2.1.2.reporterFd _ saved pc).trans (birth_fd inv src cut birth)

/-- At each saved reporter fd PC the child's RDI holds the status fd recorded at its fork. -/
theorem reporterFd_of_walk {h s w tid pre f tail p j} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (cut : h = pre ++ f :: tail)
    (birth : Birth pre f tid p) (walk : Walk rules tid p f.after tail (.reporter j) s) : ReporterFd s tid p := by
  intro r saved pc
  obtain ⟨_,_,_,_,five,_⟩ := walk.last.2.1 r saved
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have fd := src.machine.childFds.engine tid 5 _ other engine five
    simp [ChildEngineFile,ChildStdio,Llama2c.pipeFile] at fd
  exact (reporter_register inv src other gate saved pc).trans (birth_fd inv src cut birth).symm

end ProvableZdr.Gate.Proof.Extra.ChildTrack
