import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPages
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterEntry
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPauseRetry

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep.PrivateSpace
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Sub.ChildExecPath Sub.ExecIsolation.ExecReplyPathProof KernelFrame CallSetup TwoProcessFrame

/-- The first reporter edge inherits the private pages of the same recorded fork. -/
theorem enter {h s w u d es v tid p j} (old : SetupFrame s tid p) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (after_ : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (held : Holds rules tid p (.setup j) s) (step : Engine.step P s d = .next u es) (noGrowth : ExecNoGrowth) :
    Outside u tid ∨ PrivateSpace u tid := by
  rcases old.path.step_or_execve inv src after_ other index inside held step with path | ⟨answers,eq,_⟩
  · exact .inr ⟨path.storage.isolated,path.storage.regions⟩
  · subst d
    have path := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) old.path inv src other index inside held step trivial noGrowth
    exact path.imp_right (fun f => ⟨f.storage.isolated,f.storage.regions⟩)

theorem network {s u tid id ev es} (old : PrivateSpace s tid) (mem : ForkMemory s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (step : Engine.step P s (.network id ev) = .next u es) : PrivateSpace u tid := by
  obtain ⟨tasks,spaces,backing,_⟩ := network_child_tables step
  have fs := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fileSystem)
    (EngineProjection.network_view step)
  apply old.fileFrame mem mi.peerPages.2 other (.of_parent (.of_tables _ spaces fs backing))
  exact fun _ v row => ⟨v,by simpa only [KernelData.task?,tasks] using row,rfl⟩

theorem pause_resume {s u tid t e ans es} (old : PrivateSpace s tid) (mi : MachineInv s)
    (was : s.external.task? tid = some t) (blocked : t.phase = .blocked e .pause)
    (step : Engine.step P s (.resume tid ans) = .next u es) : PrivateSpace u tid := by
  have off := Procs.blocked_off_current mi.procs.choose_spec.tasks was blocked
  obtain ⟨r,ran,target⟩ := ProvableZdr.Gate.Proof.Resume.resume_cases step
  obtain ⟨_,_,eq,_⟩ := pause_retry_kernel mi.pid1.noKvm was blocked off ran
  have kernel : u.external = afterSleepInterrupt s.external tid t e := (congrArg (fun v : KernelState => v.external) target).trans eq
  let after := {t with phase := Task.Phase.interrupted e .ERESTARTNOHAND}
  have hit : u.external.task? tid = some after := by rw [kernel]; change (KernelData.setTask _ tid _).task? tid = _; simp [task?_setTask,after]
  refine ⟨?_,?_⟩
  · intro b hb sp atVM a m pb mapped back
    cases Option.some.inj (hit.symm.trans hb)
    rw [kernel] at atVM ⊢
    have pg := old.mapped _ was _ atVM _ _ _ mapped back
    exact ⟨pg.parent,pg.files,pg.allocated⟩
  · intro b hb sp atVM
    cases Option.some.inj (hit.symm.trans hb)
    rw [kernel] at atVM
    exact old.regions _ was _ atVM

end ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep.PrivateSpace
