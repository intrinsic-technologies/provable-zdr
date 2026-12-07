import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameRun
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ForkSource

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack KernelFrame CallSetup Census

/-- The child's path and the operands of the same fork, including when its context is parked. -/
structure SetupFrame (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop where
  path : PathState s tid
  session : SessionFrame s tid p
  saved : SavedOperands s tid p

namespace SetupFrame

theorem of_saved {s u tid p} (old : SetupFrame s tid p) (path : PathState u tid)
    (context : taskResume? u tid = taskResume? s tid) (bytes : ∀ a, taskByte u tid a = taskByte s tid a) :
    SetupFrame u tid p :=
  ⟨path, old.session.transport (fun r hr => ⟨r, context ▸ hr, rfl⟩) (fun _ _ _ => bytes _),
    old.saved.of_saved context bytes⟩

/-- A PID-1 instruction leaves the child's parked context intact. The private-page frame
gives the actual child's reads, including its descriptor and marker bytes. -/
theorem parent_run {h s w u tid i es v p j} (old : SetupFrame s tid p) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (after_ : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (parent : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    Outside u tid ∨ SetupFrame u tid p := by
  cases found : u.external.task? tid with
  | none => exact .inl (fun _ hit => by rw [found] at hit; contradiction)
  | some t =>
    have cur : u.external.current = some pid1 := by
      rcases pid1_run_row_or_syscall inv parent step with row | ⟨_,_,_,_,issued⟩
      · exact row.current.trans parent.1
      · obtain ⟨_,_,eq,_⟩ := Pid1Prov.measuredSyscall_pending inv parent issued.site step
        exact eq ▸ parent.1
    have same := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) src.machine other parent.1 cur step
    apply Or.inr (old.of_saved (old.path.parent_run inv src.machine after_ other held parent step) ?_ ?_)
    · cases ph : t.phase <;> simp [taskResume?, found, ← same, ph, cur, parent.1, Ne.symm other]
    · let files : ParentFileMemory s.external u.external := .of_parent
        ⟨(KernelFrame.run src.machine step).pages, fun _ off => parent_run_space inv src.machine parent step off,
          fun _ page off bound => (page.parent_run inv src.machine parent.1 step).2 off bound⟩
      exact fun a => files.task_read src.machine.peerPages.2 other old.path.storage.memory
        old.path.storage.regions old.path.storage.isolated found a

/-- The remaining kernel decisions for a setup walk: a switch to a different task, a reply,
or an accepted resume of PID 1. -/
def KernelDecision (s : KernelState) : Decision → Prop
  | .schedule t => s.external.current ≠ some t
  | .reply _ => True
  | .resume t _ => t = pid1
  | _ => False

theorem advance {h s w u d es v tid p j n} (old : SetupFrame s tid p) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (after_ : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (held : Holds rules tid p (.setup j) s) (next : Holds rules tid p (.setup n) u)
    (step : Engine.step P s d = .next u es) (small : p.statusFd < 8)
    (kern : KernelDecision s d → Outside u tid ∨ (SessionFrame u tid p ∧ SavedOperands u tid p))
    (exec : PathState.ExecReplyPath) : Outside u tid ∨ SetupFrame u tid p := by
  have actor {id task} (found : s.external.task? id = some task) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some found))
    simpa only [index, Option.some.injEq] using who
  have kernel (kind : KernelDecision s d) : Outside u tid ∨ SetupFrame u tid p := by
    rcases kern kind with outside | ⟨session, saved⟩
    · exact .inl outside
    rcases old.path.step_or_execve inv src after_ other index inside held step with path | called
    · exact .inr ⟨path, session, saved⟩
    rcases exec inv src other index old.path held next called with outside | path
    · exact .inl outside
    · exact .inr ⟨path, session, saved⟩
  cases d with
  | run i =>
    cases current : s.external.current with
    | none => simp [Engine.step, current] at step
    | some id =>
      cases chosen : s.external.userExecution? id with
      | none => simp [Engine.step, current, chosen] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · exact old.parent_run inv src after_ other held (run_selected current step) step
        · obtain ⟨session, saved⟩ := old.session.self_run_saved old.path ref step held old.saved small
          exact .inr ⟨old.path.child_run src.machine held ref step, session, saved⟩
  | schedule t =>
    by_cases same : s.external.current = some t
    · obtain ⟨rfl, _⟩ := Procs.schedule_current_identity same step
      exact .inr old
    · exact kernel same
  | network id ev =>
    have peer := PeerView.network step tid
    exact .inr (old.of_saved (old.path.network src.machine other step) peer.saved peer.byte)
  | reply => exact kernel trivial
  | resume id ans =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor found with parent | child
    · exact kernel parent
    · subst id
      have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
      exact (setup_no_resume src.machine held gate step).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

end SetupFrame
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
