import ProvableZdr.Gate.Proof.Sub.PreExec.SetupClosed
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPageSteps
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterRetry

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath
open ReporterStep CallSetup

/-- The reporter's instruction frame and the private pages needed when PID 1 runs. -/
structure ReporterState (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop where
  operands : ReporterStep.At s tid p
  pages : ReporterStep.PrivateSpace s tid

/-- The first reporter edge inherits the frame of its own recorded fork, including
when a failed execve returns the child to gate code. -/
theorem reporter_entry {h s w d u es v tid p j pre f tail}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after_ : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (cut : h = pre ++ f :: tail)
    (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s)
    (step : Engine.step P s d = .next u es) : Outside u tid ∨ ReporterState u tid p := by
  by_cases out : Outside s tid
  · exact .inl (outside_kept inv src other index step out)
  have noGrowth : ExecIsolation.ExecReplyPathProof.ExecNoGrowth := ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  have path := SetupFrame.along_uninterrupted_of_exec inv src other
    (ForkWordSrc.of_row (Kept.configSpill_at_fork Pid1Prov.outputSpill))
    (ForkWordSrc.of_row (Kept.engineWord_at_fork Pid1Prov.outputSpill))
    noGrowth outside_kept cut birth live walk
  obtain ⟨old, plain⟩ := path.resolve_left out
  obtain ⟨⟨_, prior⟩, facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have small := (birth.statusFd_bounds prior facts.machine (last_segment (cut ▸ inv.reached)).1).2
  rcases ReporterStep.enter old inv src after_ other index out walk.last plain step small noGrowth with away | state
  · exact .inl away
  · exact (PrivateSpace.enter old inv src after_ other index out walk.last step noGrowth).imp_right (fun pages => ⟨state,pages⟩)

theorem ReporterState.self_run {s u tid p i es j} (old : ReporterState s tid p) (mi : MachineInv s)
    (held : Holds rules tid p (.reporter j) s) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (small : p.statusFd < 8) : ReporterState u tid p := by
  obtain ⟨pages,state⟩ := old.pages.self_run mi old.operands.1 old.operands.2 held owner step small
  exact ⟨state,pages⟩

theorem ReporterState.parent_run {h s w u v i es tid p} (old : ReporterState s tid p)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after_ : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (other : tid ≠ pid1) (parent : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    Outside u tid ∨ ReporterState u tid p :=
  (ReporterStep.parent_run inv src other parent old.operands.1 old.operands.2 old.pages step
    (fun selected _ row => parent_processor after_ selected other row)).imp_right (fun ⟨pages,state⟩ => ⟨state,pages⟩)

theorem ReporterState.network {s u id ev es tid p} (old : ReporterState s tid p) (mi : MachineInv s)
    (other : tid ≠ pid1) (step : Engine.step P s (.network id ev) = .next u es) : ReporterState u tid p :=
  ⟨ReporterStep.network old.operands.1 old.operands.2 step, old.pages.network old.operands.1.memory mi other step⟩

theorem ReporterState.pause_resume {s u tid p j t e ans es} (old : ReporterState s tid p)
    (held : Holds rules tid p (.reporter j) s) (mi : MachineInv s) (was : s.external.task? tid = some t)
    (blocked : t.phase = .blocked e .pause) (step : Engine.step P s (.resume tid ans) = .next u es) :
    ReporterState u tid p :=
  ⟨(pause_frame held mi was blocked old.operands step).1,old.pages.pause_resume mi was blocked step⟩

theorem ReporterState.schedule {s u tid p j pick es} (old : ReporterState s tid p) (mi : MachineInv s)
    (held : Holds rules tid p (.reporter j) s)
    (normal : ∀ t e, s.external.task? tid = some t → t.phase ≠ .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK)
    (step : Engine.step P s (.schedule pick) = .next u es) : Outside u tid ∨ ReporterState u tid p :=
  (ReporterStep.schedule old.operands.1 old.operands.2 held mi normal step).imp_right
    (fun state => ⟨state,old.pages.schedule mi step⟩)

end ProvableZdr.Gate.Proof.Sub.PreExec
