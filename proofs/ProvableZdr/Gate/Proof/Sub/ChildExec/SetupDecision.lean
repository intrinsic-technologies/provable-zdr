import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitRun

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame Census
open Sub.ChildExecPath Sub.ExecIsolation

/-- A step on a surviving setup walk either runs the selected child, leaves its
context and private memory alone, or exposes its kernel completion frame. -/
inductive SetupAction (s u : KernelState) (d : Decision) (tid : Tid) : Prop where
  | child (i : StepInputs) (run : d = .run i) (ref : KernelData.UserExecution s.external tid)
  | kept (saved : taskResume? u tid = taskResume? s tid)
      (bytes : ∀ n, taskByte u tid n = taskByte s tid n)
  | kernel (kind : SetupFrame.KernelDecision s d) (frame : KernelPath s u tid)

theorem setup_action {h s w u d es tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (next : ¬ Outside u tid) (after_ : ∃ r, taskResume? u tid = some r)
    (frame : SetupFrame s tid p) (held : Holds rules tid p (.setup j) s)
    (step : Engine.step P s d = .next u es) : SetupAction s u d tid := by
  have actor {id t} (found : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index,Option.some.injEq] using who
  have kernel (kind : SetupFrame.KernelDecision s d) : SetupAction s u d tid := by
    have k := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index
      inside held step kind CompleteNoGrowthProof.execNoGrowth
    exact .kernel kind (k.resolve_left next)
  cases d with
  | run i =>
    cases current : s.external.current with
    | none => simp [Engine.step,current] at step
    | some id =>
      cases user : s.external.userExecution? id with
      | none => simp [Engine.step,current,user] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · have parent := run_selected current step
          refine .kept (CredentialConfig.parent_saved inv src.machine other parent step) ?_
          obtain ⟨r,shown⟩ := after_
          cases found : u.external.task? tid with
          | none => simp [taskResume?,found] at shown
          | some t => exact parent_run_reads inv src.machine parent other frame.path.storage.isolated step found
        · exact .child i rfl ref
  | schedule pick =>
    by_cases same : s.external.current = some pick
    · obtain ⟨rfl,_⟩ := Procs.schedule_current_identity same step
      exact .kept rfl (fun _ => rfl)
    · exact kernel same
  | network id event => exact .kept (PeerView.network step tid).saved (PeerView.network step tid).byte
  | reply answers => exact kernel trivial
  | resume id answers =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor found with parent | child
    · exact kernel parent
    · subst id
      have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
      exact (setup_no_resume src.machine held gate step).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec
