import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.IngressArchive
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.PeerInput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ScheduleWait
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.IOIngress
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitIngress

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem exitingCannotReturn {h w} {e : Edge} {tid t t' work}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (found : e.before.external.task? tid = some t) (ph : t.phase = .exiting work)
    (other : tid ≠ pid1) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (after : e.after.external.task? tid = some t') (live : t'.exitWork = none) : False := by
  have framed (frame : ExitingDescriptorFrame e.before e.after tid) : False := by
    have same := frame.work
    simp only [found,after,Option.bind_some,live] at same
    simp [Task.exitWork,ph] at same
  by_cases own : e.actor = some tid
  · obtain ⟨s,d,u,es⟩ := e
    cases d with
    | schedule who =>
      cases Option.some.inj own
      by_cases sel : s.external.current = some tid
      · obtain ⟨eq,_⟩ := Procs.schedule_current_identity (u := u) sel step
        subst u
        exact framed (ExitingDescriptorFrame.ofTables rfl rfl rfl rfl)
      · exact framed (ExitingDescriptorFrame.scheduleBack inv src sel found ph step)
    | resume who a =>
      cases Option.some.inj own
      obtain ⟨_,_,task,entry,wait,_,_,hit,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
      cases Option.some.inj (found.symm.trans hit)
      cases ph.symm.trans blocked
    | run inputs =>
      have sel : s.external.current = some tid := own
      cases ex : s.external.userExecution? tid with
      | none => simp [Engine.step,sel,ex] at step
      | some ref =>
        have row : s.external.task? tid = some ref.task := (Option.some_get ref.present).symm
        cases Option.some.inj (found.symm.trans row)
        cases ph.symm.trans (Procs.user_of_isUser ref.user)
    | reply answers =>
      have sel : s.external.current = some tid := own
      cases KernelFrame.reply src.machine step with
      | syscall call r pending ran done_ =>
        cases Option.some.inj (call.selected.symm.trans sel)
        obtain ⟨_,hit,active⟩ := pendingSyscall_lookup call
        cases Option.some.inj (found.symm.trans hit)
        cases ph.symm.trans active
      | exit r cur hit was raw done_ =>
        cases Option.some.inj (cur.symm.trans sel)
        cases Option.some.inj (found.symm.trans hit)
        cases Task.Phase.exiting.inj (ph.symm.trans was)
        have exits : r.outcome = .exits := by
          cases stage : work.stage with
          | cleanup =>
            obtain ⟨_,_,_,_,ran⟩ := KernelStop.cleanup_outcome (answers := answers) inv src.extra.stop src.machine cur found ph stage
            simp only [Syscalls.runOutcome,ran] at raw
            cases answers <;> cases raw
            rfl
          | release => exact (KernelFrame.exit_release_result src.machine.pid1.noKvm src.machine.sockets cur found stage raw).1
          | notify => exact (KernelFrame.exit_notify_result src.machine cur found ph stage raw).1
        simp only [Engine.completeSyscall,Rseq.guardTransition,exits] at done_
        split at done_ <;> try contradiction
        split at done_ <;> try contradiction
        rename_i guard
        cases done_
        simp [after,live] at guard
      | start cur hit was =>
        cases Option.some.inj (cur.symm.trans sel)
        cases Option.some.inj (found.symm.trans hit)
        cases ph.symm.trans was
    | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => contradiction
  · exact framed (ExitingDescriptorFrame.peerStep inv src other found ph own step)

theorem exitingResourceStep {h w} {e : Edge} {tid t work pipe}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (found : e.before.external.task? tid = some t) (phase : t.phase = .exiting work)
    (other : tid ≠ pid1) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (old : RecordedResources e.before tid pipe) : RecordedResources e.after tid pipe := by
  refine ⟨fun _ row live => (exitingCannotReturn inv src found phase other step row live).elim,?_⟩
  intro t' next after ph early
  exact ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitLifetime
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.exitingStepCases) inv src found phase other
      (old.early t work found phase) step after ph early).2

def PendingReplyResources : Prop :=
  ∀ {h s w u tid pipe answers es}, Invariant installed h s w → SourceFacts h s →
    EngineInput s tid pipe → s.external.current = some tid →
    Engine.step P s (.reply answers) = .next u es →
    (∃ t, s.external.task? tid = some t ∧ t.exitWork = none) → RecordedResources u tid pipe

theorem recordedResourceStepOfReply (safe : Llama2c.PrefixConfined engineElf) (reply : PendingReplyResources) :
    RecordedResourceStep := by
  intro h w e tid pipe inv src other outstanding present step prior
  obtain ⟨t,row⟩ := present
  cases fresh : t.exitWork with
  | some work =>
    have phase : t.phase = .exiting work := by
      cases ph : t.phase <;> simp_all [Task.exitWork]
    exact exitingResourceStep inv src row phase other step prior
  | none =>
    have input := prior.live _ row fresh
    have alive (kept : ∀ b, e.after.external.task? tid = some b → EngineInput e.after tid pipe ∧ b.exitWork = none) :
        RecordedResources e.after tid pipe := by
      refine ⟨fun b hit _ => (kept b hit).1,?_⟩
      intro b wk hit ph _
      have live := (kept b hit).2
      simp [Task.exitWork,ph] at live
    have framed (frame : ExitingDescriptorFrame e.before e.after tid) : RecordedResources e.after tid pipe := by
      apply alive
      intro b hit
      have same := frame.work
      exact ⟨input.peer frame,by simpa only [hit,row,Option.bind_some,fresh] using same⟩
    have actor := fun {who} (act : e.actor = some who) => ProvableZdr.Gate.Proof.Frame.actor_of_lifetime inv outstanding step act
    obtain ⟨s,d,u,es⟩ := e
    cases d with
    | schedule who =>
      have ready := Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions
      have free := (WaitFree.live src safe input.image row fresh).schedule ready step
      refine ⟨fun b hit _ => input.schedule src.machine step hit,?_⟩
      intro b wk hit ph _
      have kept := input.schedule src.machine step hit
      exact ⟨kept.image,kept.stdin,by simpa only [ph,WaitFreePhase] using free b hit⟩
    | network id event => exact framed (ExitingDescriptorFrame.network step)
    | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (KernelFrame.accepted src.machine step).elim
    | resume owner answers =>
      rcases actor (who := owner) rfl with rfl | rfl
      · exact framed (ExitingDescriptorFrame.parentResume inv src other row step)
      · exact (Step.Result.noConfusion ((src.extra.replay.rejectResume safe other input.image.2 answers).symm.trans step))
    | run inputs =>
      cases sel : s.external.current with
      | none => simp [Engine.step,sel] at step
      | some owner =>
        rcases actor (who := owner) sel with rfl | rfl
        · exact framed (ExitingDescriptorFrame.parentRun inv src other sel step)
        · exact ⟨fun b hit _ => input.run src.machine step hit,
            fun _ _ hit ph _ => runExitIngress src.machine input sel step hit ph⟩
    | reply answers =>
      cases sel : s.external.current with
      | none =>
        obtain ⟨_,facts⟩ := src.machine.procs
        have clear : s.external.notifyingChild = none := facts.noNotification
        simp [Engine.step,sel,clear] at step
      | some owner =>
        rcases actor (who := owner) sel with rfl | rfl
        · exact alive (fun _ hit => parentInput inv src safe input row fresh sel step hit)
        · exact reply inv src input sel step ⟨_,row,fresh⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
