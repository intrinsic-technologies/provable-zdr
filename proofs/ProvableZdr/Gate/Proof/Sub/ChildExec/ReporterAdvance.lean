import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterPeer
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterRun
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath KernelFrame
open Sub.SealSite.ChildGate

private theorem parent_run_saved {h s w u tid i es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (cur : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) : taskResume? u tid = taskResume? s tid := by
  have active := run_selected cur step
  have atU : u.external.current = some pid1 := by
    rcases Census.pid1_run_row_or_syscall inv active step with row | ⟨_,_,_,_,issued⟩
    · exact row.current.trans cur
    · obtain ⟨_,_,states,_⟩ := Pid1Prov.measuredSyscall_pending inv active issued.site step
      exact states ▸ cur
  have tasks := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) src.machine other cur atU step
  cases found : s.external.task? tid with
  | none => simp [taskResume?,tasks,found]
  | some t => cases ph : t.phase <;> simp [taskResume?,tasks,found,ph,cur,atU,Ne.symm other]

/-- The write-result and exit conditions persist on every accepted edge
starting in the reporter, including turns taken by PID 1. -/
theorem advance {h s w u d es tid p j xs} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (held : Holds rules tid p (.reporter j) s) (state : ReporterState s tid p)
    (small : p.statusFd < 8) (old : Positions s tid p.status xs)
    (step : Engine.step P s d = .next u es) : Positions u tid p.status (xs ++ [⟨s,d,u,es⟩]) := by
  have actor {id task} (hit : s.external.task? id = some task) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some hit))
    simpa only [index,Option.some.injEq] using who
  cases d with
  | run i =>
    have quiet : preExecObservation tid p.status ⟨s,.run i,u,es⟩ = none := rfl
    cases cur : s.external.current with
    | none => simp [Engine.step,cur] at step
    | some id =>
      cases active : s.external.userExecution? id with
      | none => simp [Engine.step,cur,active] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with parent | child
        · subst id
          intro r shown
          exact (old r ((parent_run_saved inv src other cur step).symm.trans shown)).same (quiet_snoc quiet)
        · subst id
          intro r shown
          exact (self_run held state.2.1.1 state.2.1.2 ref old step small r shown).same (quiet_snoc quiet)
  | schedule pick => exact schedule_rows held state.2.1.1 old src.machine step
  | network id ev =>
    intro r shown
    exact (old r ((PeerView.network step tid).saved.symm.trans shown)).same (quiet_snoc rfl)
  | resume id ans =>
    obtain ⟨_,_,t,e,wait,_,_,was,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor was with rfl | rfl
    · exact parent_resume src other old step
    · exact own_resume src other inside held state old was blocked step
  | reply ans =>
    cases KernelFrame.reply src.machine step with
    | @syscall id call result pending ran done_ =>
      rcases actor (TaskAt.lookup call.toTaskAt) with rfl | rfl
      · exact parent_reply inv src index other call.selected old step
      · exact own_reply src.machine other held state.2.1.2 small old call pending step
    | @exit id task work raw selected found ph =>
      rcases actor found with rfl | rfl
      · exact parent_reply inv src index other selected old step
      · exact (inside (fun t hit => .inr ⟨work, Option.some.inj (found.symm.trans hit) ▸ ph⟩)).elim
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
