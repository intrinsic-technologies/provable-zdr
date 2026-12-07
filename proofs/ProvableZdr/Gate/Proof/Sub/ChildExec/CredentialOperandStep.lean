import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOperandRun

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame Census
open Sub.ChildExecPath Sub.ExecIsolation

theorem parent_saved {h s w u i es tid} (inv : Invariant installed h s w) (mi : MachineInv s) (other : tid ≠ pid1)
    (parent : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    taskResume? u tid = taskResume? s tid := by
  have cur : u.external.current = some pid1 := by
    rcases pid1_run_row_or_syscall inv parent step with row | ⟨_,_,_,_,issued⟩
    · exact row.current.trans parent.1
    · obtain ⟨_,_,eq,_⟩ := Pid1Prov.measuredSyscall_pending inv parent issued.site step
      exact eq ▸ parent.1
  have same := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) mi other parent.1 cur step
  cases row : u.external.task? tid with
  | none => simp [taskResume?, ←same, row]
  | some t => cases ph : t.phase <;> simp [taskResume?, ←same, row, ph, cur, parent.1, Ne.symm other]

/-- An accepted step preserves the live or parked ABI arguments of a setup
child. The trace supplies the uninterrupted source and the two CONFIG fields. -/
theorem step_args {h s w u d es tid p j} (inv : Invariant installed h s w)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (next : ¬ Outside u tid) (frame : SetupFrame s tid p) (held : Holds rules tid p (.setup j) s)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code)
    (old : OperandRows s tid) (words : ∀ k, taskBytes s tid (slot k).toNat (leBytes 8 65534))
    (step : Engine.step P s d = .next u es) : OperandRows u tid := by
  have src := inv.sourceFacts
  have actor {id t} (found : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index,Option.some.injEq] using who
  have kernel (kind : SetupFrame.KernelDecision s d) : OperandRows u tid := by
    have k := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index
      inside held step kind CompleteNoGrowthProof.execNoGrowth
    exact old.kernel (k.resolve_left next) plain
  cases d with
  | run i =>
    cases current : s.external.current with
    | none => simp [Engine.step,current] at step
    | some id =>
      cases user : s.external.userExecution? id with
      | none => simp [Engine.step,current,user] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · exact fun r hr => old r (parent_saved inv src.machine other (run_selected current step) step ▸ hr)
        · exact self_run_args frame held ref old words step
  | schedule pick =>
    by_cases same : s.external.current = some pick
    · obtain ⟨rfl,_⟩ := Procs.schedule_current_identity same step
      exact old
    · exact kernel same
  | network id ev => exact fun r hr => old r ((PeerView.network step tid).saved ▸ hr)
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
