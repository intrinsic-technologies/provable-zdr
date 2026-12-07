import ProvableZdr.Gate.TraceProofs.JointRetirement

/-! Finite selected child tails after a solo inline exit. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls ProvableZdr.Gate.Proof

/-- The selected child is either executing one of its ordinary exit stages, or
the kernel has an idle notification for the wait status already seen solo. -/
inductive ChildTerminal (j : KernelState) (d : Decision) (tid : Tid) (sink : PipeId) (status : ExitStatus) : Prop where
  | work {t w} (found : j.external.task? tid = some t) (phase : t.phase = .exiting w)
      (reply : ∀ ans, d = .reply ans → w.status = status ∧
        (j.external.current = none → j.external.notifyingChild ≠ some tid.toProcessId) ∧ match w.stage with
        | .cleanup => w.childTidStore = none ∧ t.robustHead = 0 ∧ Exit.mmShared j.external tid t = false
        | .release => ∃ table reader f, ChildReleaseFiles (finishExitStage j.external tid w .notify) t table reader f sink
        | .notify => LastChildThread j.external tid t status) : ChildTerminal j d tid sink status
  | queued {proc} (idle : j.external.current = none) (waiting : j.external.notifyingChild = some tid.toProcessId)
      (found : j.external.process? tid.toProcessId = some proc) (code : proc.exitStatus = some status) : ChildTerminal j d tid sink status

/-- After an inline solo exit, all selected schedules, all three ordinary exit
stages, and an idle parent notification align without any further solo steps.
The prefix may stop in any stage. The sites concern each actual selected edge;
the gate’s other turns can occur between them. -/
theorem align_terminal_prefix {tid : Tid} {left right : PipeId} {status prior soloEvents jointTail soloTail}
    (es : List Edge) (already : Event.exit tid.toProcessId status ∈ soloEvents)
    (sites : ∀ e ∈ es, ChildTerminal e.before e.decision tid left status)
    (selected : ∀ e ∈ es, ChildSink.selected tid e = true)
    (admitted : ∀ e ∈ es, Engine.step P e.before e.decision = .next e.after e.events)
    (rest : ReplayAlignment tid left right (prior ++ es.flatMap Edge.events) soloEvents jointTail soloTail) :
    ReplayAlignment tid left right prior soloEvents (es ++ jointTail) soloTail := by
  induction es generalizing prior with
  | nil => simpa using rest
  | cons edge es ih =>
    have tail := ih (prior := prior ++ edge.events) (fun e h => sites e (List.mem_cons_of_mem _ h))
      (fun e h => selected e (List.mem_cons_of_mem _ h)) (fun e h => admitted e (List.mem_cons_of_mem _ h))
      (by simpa [List.append_assoc] using rest)
    have site := sites edge List.mem_cons_self
    have pick := selected edge List.mem_cons_self
    have step := admitted edge List.mem_cons_self
    obtain ⟨j,d,u,log⟩ := edge
    change Engine.step P j d = .next u log at step
    cases site with
    | @work t w found phase reply =>
      rcases selected_exiting found phase (fun ans eq => (reply ans eq).2.1) pick step with rfl | ⟨ans,rfl,active⟩
      · obtain ⟨rfl,_,_,_⟩ := exit_schedule_frame found phase step
        exact align_exit_schedule found phase step (by simpa using tail)
      · obtain ⟨rfl,_,site⟩ := reply ans rfl
        cases stage : w.stage <;> rw [stage] at site
        case cleanup =>
          obtain ⟨started,robust,privateSpace⟩ := site
          have observed := step
          rw [cleanup_packet active found phase stage started robust privateSpace] at observed
          split at observed <;> try contradiction
          obtain ⟨_,rfl⟩ := Step.Result.next.inj observed
          exact align_cleanup active found phase stage started robust privateSpace step already (by simpa using tail)
        case release =>
          obtain ⟨table,reader,f,files⟩ := site
          obtain ⟨_,rfl,_,_,_,_⟩ := release_reply_frame active found phase stage files step
          exact align_resource_release active found phase stage files step already (by simpa using tail)
        case notify => exact align_retirement active found phase stage site step already tail
    | queued idle waiting found code =>
      dsimp only at idle waiting found
      cases d <;> first
        | exact align_idle_notification idle waiting step found code already tail
        | simp [Engine.step,idle,waiting] at step

end ProvableZdr.Gate.FrameProofs
