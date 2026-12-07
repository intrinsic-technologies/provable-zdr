import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterRunFrame

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Sub.ChildExecPath Sub.ExecIsolation.ExecReplyPathProof KernelFrame

/-- The physical operands a reporter keeps between accepted edges. -/
abbrev At (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop := Frame s tid p ∧ SavedOperands s tid p

theorem of_setup {s tid p} (old : SetupFrame s tid p) : At s tid p :=
  ⟨⟨old.path.storage.memory,old.path.cpu,fun r hr => (old.path.stack r hr).1,old.session⟩,old.saved⟩

private theorem kernel_entry {s u tid p j} (old : SetupFrame s tid p) (held : Holds rules tid p (.setup j) s)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code)
    (frame : KernelPath s u tid) : At u tid p := by
  refine ⟨⟨frame.storage.memory,frame.cpu,fun r hr => (frame.stack r hr).1,
    old.session.transport (fun r hr => (frame.context _ hr).rbx) (fun r hr _ => frame.reads r hr _)⟩,?_⟩
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildRun ProvableZdr.Gate.Proof.Extra.ChildTrack.before_reporter)
  · intro r hr
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupKernelOperands
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeOrigin.number) (frame.context r hr) held
      (pc := 0x400190) (by decide +kernel) old.saved.dupNumber (fun t e => plain t e _)
  · intro svc r hr
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupKernelOperands
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeOrigin.number) (frame.context r hr) held _ (old.saved.serviceNumbers svc)
      (fun t e => plain t e _)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc,svc.listed,rfl⟩)
  · intro r hr
    cases frame.context r hr with
    | saved shown =>
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupKernelOperands
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.setup_before_reporter) held shown
    | completed e v shown =>
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupKernelOperands
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.setup_before_reporter) (r := entryView e) held shown
    | restarted t e code hit ph => exact (plain t e code hit ph).elim

/-- The first edge into the reporter phase has a physical frame, including a kernel
edge across which the walk changes phase while the child is dormant. -/
theorem enter {h s w u d es v tid p j} (old : SetupFrame s tid p) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (after_ : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (held : Holds rules tid p (.setup j) s)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code)
    (step : Engine.step P s d = .next u es) (small : p.statusFd < 8) (noGrowth : ExecNoGrowth) :
    Outside u tid ∨ At u tid p := by
  have actor {id task} (hit : s.external.task? id = some task) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some hit))
    simpa only [index,Option.some.injEq] using who
  have kern (kind : SetupFrame.KernelDecision s d) : Outside u tid ∨ At u tid p := by
    have path := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) old.path inv src other index inside held step kind noGrowth
    exact path.imp_right (kernel_entry old held plain)
  cases d with
  | run i =>
    cases cur : s.external.current with
    | none => simp [Engine.step,cur] at step
    | some id =>
      cases active : s.external.userExecution? id with
      | none => simp [Engine.step,cur,active] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · exact (old.parent_run inv src after_ other held (run_selected cur step) step).imp_right of_setup
        · obtain ⟨mem,cpu,sp,session,saved⟩ := reporter_entry_run old src.machine held ref step small
          exact .inr ⟨⟨mem,cpu,sp,session⟩,saved⟩
  | network id ev =>
    have peer := PeerView.network step tid
    exact .inr (of_setup (old.of_saved (old.path.network src.machine other step) peer.saved peer.byte))
  | schedule pick =>
    by_cases same : s.external.current = some pick
    · obtain ⟨rfl,_⟩ := Procs.schedule_current_identity same step
      exact .inr (of_setup old)
    · exact kern same
  | reply => exact kern trivial
  | resume id ans =>
    obtain ⟨_,_,_,_,_,_,_,hit,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor hit with parent | child
    · exact kern parent
    · subst id
      have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
      exact (setup_no_resume src.machine held gate step).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

end ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
