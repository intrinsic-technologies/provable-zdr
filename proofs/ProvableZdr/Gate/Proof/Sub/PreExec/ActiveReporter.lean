import ProvableZdr.Gate.Proof.Sub.PreExec.ParentCall
import ProvableZdr.Gate.Proof.Sub.PreExec.Restart

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath CallSetup ReporterStep

abbrev ActiveReporter (s : KernelState) (tid : Tid) (p : AttemptChannels) := ReporterState s tid p ∧ NormalAt s tid

/-- Only the reporter's blocked scalar marker write remains after the parent,
scheduler, reporter replies and pause retry have been accounted for. -/
def WriteRetry : Prop :=
  ∀ {h s w u tid p j n ans es t e file addr}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    outstandingChild h = some tid → ¬ Outside s tid → Holds rules tid p (.reporter j) s →
    Holds rules tid p (.reporter n) u → ActiveReporter s tid p → s.external.task? tid = some t →
    t.phase = .blocked e (.pipeWrite file addr 1 0) →
    Engine.step P s (.resume tid ans) = .next u es → Outside u tid ∨ ActiveReporter u tid p

private theorem enter : EntryFor ActiveReporter := by
  intro h s w d u es v tid p j pre f tail inv src after_ other index cut birth live walk step
  rcases reporter_entry inv src after_ other index cut birth live walk step with out | frame
  · exact .inl out
  exact (normal_entry inv src other index cut birth live walk step).imp_right (fun clean => ⟨frame,clean⟩)

private theorem advance (write : WriteRetry) : AdvanceFor ActiveReporter := by
  rintro h s w d u es v tid p j n ⟨old,normal⟩ inv src after_ other index inside held next step small
  have who {id t} (found : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have dom := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index,Option.some.injEq] using dom
  have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
  cases d with
  | run i =>
    cases cur : s.external.current with
    | none => simp [Engine.step,cur] at step
    | some id =>
      cases active : s.external.userExecution? id with
      | none => simp [Engine.step,cur,active] at step
      | some ref =>
        rcases who (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · have parent := run_selected cur step
          exact (old.parent_run inv src after_ other parent step).imp_right
            (fun state => ⟨state,normal_parent_run inv src.machine other parent normal step⟩)
        · exact .inr ⟨old.self_run src.machine held ref step small,normal_self_run src.machine ref step⟩
  | schedule pick =>
    exact (old.schedule src.machine held normal step).imp_right
      (fun state => ⟨state,normal_schedule old.operands.1.cpu normal src.machine step⟩)
  | network id ev =>
    exact .inr ⟨old.network src.machine other step,
      fun t e hit => normal t e ((PeerView.network step tid).task ▸ hit)⟩
  | resume id ans =>
    obtain ⟨_,_,t,e,wait,_,_,row,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases who row with rfl | rfl
    · exact old.parent_resume_at PeerRegisters.parent_retry src other held step normal
    · rcases held.1.2 gate t e wait row blocked with ⟨_,_,rfl⟩ | ⟨_,_,file,_,rfl⟩
      · exact .inr ⟨old.pause_resume held src.machine row blocked step,
          (pause_frame held src.machine row blocked old.operands step).2⟩
      · exact write inv src other index inside held next ⟨old,normal⟩ row blocked step
  | reply ans =>
    cases KernelFrame.reply src.machine step with
    | @syscall id call r pending ran done_ =>
      rcases who (TaskAt.lookup call.toTaskAt) with rfl | rfl
      · exact old.parent_reply_at PeerRegisters.parent_call inv src other index held call.selected step normal
      · exact (old.own_reply inv src other call pending gate held next step ran done_).imp_right
          (fun state => ⟨state,normal_own_reply src.machine other held call pending step ran done_⟩)
    | @exit id task work r cur found phase =>
      rcases who found with rfl | rfl
      · exact old.parent_reply_at PeerRegisters.parent_call inv src other index held cur step normal
      · apply False.elim (inside ?_)
        intro t hit
        cases Option.some.inj (found.symm.trans hit)
        exact .inr ⟨work,phase⟩
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

theorem runs_of_write_retry {h s w tid i} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (owner : KernelData.UserExecution s.external tid)
    (gate : childExecutable s tid ≠ some 4) (write : WriteRetry) : PathState.Runs s i :=
  runs_of_cases inv src other owner gate (setup_case inv src)
    (reporter_case inv src (reporter_physical_of_induction inv src enter (advance write) And.left))

end ProvableZdr.Gate.Proof.Sub.PreExec
