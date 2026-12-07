import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialCpu
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame
open Sub.ChildExecPath Sub.ExecIsolation

/-- Across any accepted setup step with a surviving child, both CONFIG ID fields
keep the same physical bytes. Kernel completions supply arbitrary-address reads. -/
theorem step_ids {h s w u d es tid p j} (inv : Invariant installed h s w)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (next : ¬ Outside u tid) (later : ∃ r, taskResume? u tid = some r)
    (old : SetupFrame s tid p) (held : Holds rules tid p (.setup j) s)
    (step : Engine.step P s d = .next u es) : SameIds s u tid := by
  have src := inv.sourceFacts
  have actor {id t} (found : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index,Option.some.injEq] using who
  have kernel (kind : SetupFrame.KernelDecision s d) : SameIds s u tid := by
    have k := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) old.path inv src other index
      inside held step kind
      (fun call mi child path pending number => CompleteNoGrowthProof.execNoGrowth call mi child path pending number)
    obtain ⟨r,found⟩ := later
    exact fun kind j => (k.resolve_left next).reads r found _
  cases d with
  | run i =>
    cases current : s.external.current with
    | none => simp [Engine.step,current] at step
    | some id =>
      cases user : s.external.userExecution? id with
      | none => simp [Engine.step,current,user] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · obtain ⟨_,resumed⟩ := later
          cases found : u.external.task? tid with
          | none => simp [taskResume?,found] at resumed
          | some task =>
            exact fun _ _ => parent_run_reads inv src.machine (run_selected current step) other
              old.path.storage.isolated step found _
        · exact self_run_ids old.session old.path ref step held
  | schedule pick =>
    by_cases same : s.external.current = some pick
    · obtain ⟨rfl,_⟩ := Procs.schedule_current_identity same step
      exact .same rfl
    · exact kernel same
  | network id ev => exact fun _ _ => (PeerView.network step tid).byte _
  | reply answers => exact kernel trivial
  | resume id answers =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor found with parent | child
    · exact kernel parent
    · subst id
      have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
      exact (setup_no_resume src.machine held gate step).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
