import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPageSteps
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterRetry
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentProcessor

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open ReporterStep KernelFrame CallSetup

/-- A scheduler restart of the marker restores its original syscall number. -/
def OrdinaryRestart (s : KernelState) (tid : Tid) : Prop :=
  ∀ t e, s.external.task? tid = some t → t.phase ≠ .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK

/-- The reporter's source operands together with the two facts needed at later peer edges. -/
def ReporterState (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop :=
  PrivateSpace s tid ∧ At s tid p ∧ OrdinaryRestart s tid

theorem reporterEnter {h s w u d es v tid p j} (old : SetupFrame s tid p)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after_ : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (inside : ¬ Outside s tid) (held : Holds rules tid p (.setup j) s)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code)
    (step : Engine.step P s d = .next u es) (small : p.statusFd < 8)
    (lengths : Sub.ExecIsolation.ExecReplyPathProof.ExecNoGrowth) : Outside u tid ∨ ReporterState u tid p := by
  rcases ReporterStep.enter old inv src after_ other index inside held plain step small lengths with out | frame
  · exact .inl out
  rcases PrivateSpace.enter old inv src after_ other index inside held step lengths with out | space
  · exact .inl out
  by_cases kernel : SetupFrame.KernelDecision s d
  · rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) old.path inv src other index inside held
      step kernel lengths with out | row
    · exact .inl out
    refine .inr ⟨space,frame,?_⟩
    intro t e found phase
    obtain ⟨b,was,prev⟩ := row.interrupted _ _ _ found phase
    exact plain b e _ was prev
  · refine .inr ⟨space,frame,?_⟩
    apply fun t e => (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.nonkernel_uninterrupted) src plain inside held step ?_ kernel t e _
    intro id t found
    have who := inv.endpoint.refined.lifetime.domain.task id
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index,Option.some.injEq] using who

theorem reporterSelfRun {s u i es tid p j} (old : ReporterState s tid p) (mi : MachineInv s)
    (held : Holds rules tid p (.reporter j) s) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (small : p.statusFd < 8) : ReporterState u tid p := by
  obtain ⟨space,frame,saved⟩ := old.1.self_run mi old.2.1.1 old.2.1.2 held owner step small
  refine ⟨space,⟨frame,saved⟩,?_⟩
  have transfer {k : KernelData} (kept : ChildKept s.external k) {t e c} (found : k.task? tid = some t)
      (phase : t.phase = .interrupted e c) : False := by
    obtain ⟨b,was,fields⟩ := kept.tasks _ _ found
    cases Option.some.inj ((TaskAt.lookup owner.toTaskAt).symm.trans was)
    have wait := fields.2.2.2.1 e (.inr ⟨c,phase⟩)
    rcases wait with ⟨_,ph⟩ | ⟨_,ph⟩ <;> cases (Procs.user_of_isUser owner.user).symm.trans ph
  intro t e found phase
  rcases (KernelFrame.run mi step).tasks with kept | ⟨actor,mid,caller,entry,_,kept,_,eq⟩
  · exact transfer kept found phase
  · rw [eq,task?_setTask] at found
    split at found
    · cases found; cases phase
    · exact transfer kept found phase

theorem reporterParentRun {h s w u i es v tid p} (old : ReporterState s tid p)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (after_ : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (other : tid ≠ pid1) (cur : s.external.current = some pid1) (step : Engine.step P s (.run i) = .next u es) :
    Outside u tid ∨ ReporterState u tid p := by
  have active := run_selected cur step
  rcases parent_run inv src other active old.2.1.1 old.2.1.2 old.1 step
      (fun sel _ row => parent_processor after_ sel other row) with out | ⟨space,frame,saved⟩
  · exact .inl out
  have atU : u.external.current = some pid1 := by
    rcases Census.pid1_run_row_or_syscall inv active step with row | ⟨_,_,_,_,issued⟩
    · exact row.current.trans cur
    · obtain ⟨_,_,states,_⟩ := Pid1Prov.measuredSyscall_pending inv active issued.site step
      exact states ▸ cur
  have same := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) src.machine other cur atU step
  exact .inr ⟨space,⟨frame,saved⟩,fun t e found => old.2.2 t e (same ▸ found)⟩

theorem reporterSchedule {s u tid p j pick es} (old : ReporterState s tid p) (mi : MachineInv s)
    (held : Holds rules tid p (.reporter j) s) (step : Engine.step P s (.schedule pick) = .next u es) :
    Outside u tid ∨ ReporterState u tid p := by
  refine (ReporterStep.schedule old.2.1.1 old.2.1.2 held mi old.2.2 step).imp_right fun frame =>
    ⟨old.1.schedule mi step,frame,?_⟩
  intro t e found phase
  obtain ⟨_,was,_⟩ := (KernelFrame.schedule mi step).tasks.tasks _ _ found
  have stored := (SwitchContext.schedule old.2.1.1.cpu mi step was).stored _ found
  rw [phase] at stored
  obtain ⟨b,hit,prev⟩ := stored.2
  exact old.2.2 b e hit prev

theorem reporterNetwork {s u tid p id ev es} (old : ReporterState s tid p) (mi : MachineInv s)
    (other : tid ≠ pid1) (step : Engine.step P s (.network id ev) = .next u es) : ReporterState u tid p :=
  ⟨old.1.network old.2.1.1.memory mi other step, ReporterStep.network old.2.1.1 old.2.1.2 step,
    fun t e row => old.2.2 t e ((PeerView.network step tid).task ▸ row)⟩

theorem reporterPause {s u tid p j t e ans es} (old : ReporterState s tid p) (mi : MachineInv s)
    (held : Holds rules tid p (.reporter j) s) (was : s.external.task? tid = some t)
    (blocked : t.phase = .blocked e .pause) (step : Engine.step P s (.resume tid ans) = .next u es) :
    ReporterState u tid p :=
  ⟨old.1.pause_resume mi was blocked step,pause_frame held mi was blocked old.2.1 step⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
