import ProvableZdr.Gate.Contracts.CallSetup.ParkedContext
import ProvableZdr.Gate.Contracts.CallSetup.WrapperExternal
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge

/-- While the only task is a parked PID 1, a kernel step retains the saved
parent context. Scheduling it runs the actual signal and rseq return path. -/
theorem parked_only_parent {h s w d u es task ctx} (inv : Invariant installed h s w)
    (dom : ProcessDomain s.external none) (found : s.external.task? pid1 = some task)
    (parked : task.phase = .parked ctx) (step : Engine.step P s d = .next u es) :
    Control.scrubContext u = Control.scrubContext s := by
  obtain ⟨ref,atTask,refTask⟩ := taskAt?_of_task? found
  have missing {tid} (other : tid ≠ pid1) : s.external.task? tid = none := by
    cases look : s.external.task? tid with
    | none => rfl
    | some t => exact (other (dom.onlyTask _ _ look)).elim
  have groupLives : (s.external.process? task.process).bind (·.groupExit) = none := by
    obtain ⟨t,existsTask,group,_⟩ := inv.endpoint.pid1Process.task
    cases Option.some.inj (found.symm.trans existsTask)
    obtain ⟨p,proc,exitFlag,_⟩ := inv.endpoint.pid1Process.group
    simp [group,proc,exitFlag]
  cases d with
  | schedule tid =>
    by_cases same : tid = pid1
    · subst tid
      exact (parked_parent_context inv found parked groupLives step).2
    · have absent := missing same
      simp [Engine.step,Engine.schedule,Id.run,KernelData.taskAt?,absent] at step
      split at step <;> contradiction
  | run inputs =>
    cases cur : s.external.current with
    | none => simp [Engine.step,cur] at step
    | some tid =>
      by_cases same : tid = pid1
      · subst tid
        have noUser : s.external.userExecution? pid1 = none := by
          simp [KernelData.userExecution?,atTask,refTask,parked,Task.Phase.isUser]
        simp [Engine.step,cur,noUser] at step
      · have noUser : s.external.userExecution? tid = none := by
          simp [KernelData.userExecution?,KernelData.taskAt?,missing same]
        simp [Engine.step,cur,noUser] at step
  | reply answers =>
    have notify : s.external.notifyParent answers = none := by
      cases n : s.external.notifyingChild with
      | none => simp [KernelData.notifyParent,n]
      | some pid =>
        cases g : s.external.process? pid with
        | none => simp [KernelData.notifyParent,n,g]
        | some group =>
          simp [KernelData.notifyParent,n,g,dom.allGroupsLive inv.endpoint.pid1Process g]
    cases cur : s.external.current with
    | none => simp [Engine.step,cur,notify] at step
    | some tid =>
      by_cases same : tid = pid1
      · subst tid
        have pending : s.external.pendingSyscall? pid1 = none := by
          simp [KernelData.pendingSyscall?,atTask,refTask,parked,Task.Phase.syscallEntry?]
        simp [Engine.step,cur,pending,found,parked] at step
      · have absent := missing same
        have pending : s.external.pendingSyscall? tid = none := by
          simp [KernelData.pendingSyscall?,KernelData.taskAt?,absent]
        simp [Engine.step,cur,pending,absent] at step
  | resume tid answers =>
    have reject := VM.engine_resume_notBlocked (p := P) (s := s) tid answers (by
      intro t lookup entry wait
      have same := dom.onlyTask _ _ lookup
      subst tid
      cases Option.some.inj (found.symm.trans lookup)
      rw [parked]
      intro bad
      cases bad)
    rw [reject] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (external_reap_frame step).1
  | trigger file answers =>
    exact (wrapper_peer_of_external step (.inr (.inl ⟨_,_,rfl⟩))
      ⟨⟨s,.trigger file answers,u,es⟩,0⟩ rfl).1
  | network id event =>
    exact (wrapper_peer_of_external step (.inl ⟨_,_,rfl⟩)
      ⟨⟨s,.network id event,u,es⟩,0⟩ rfl).1

/-- At any visible PID-1 source with no outstanding child, every edge that
records no parent instruction preserves the entire captured parent context. -/
theorem visible_parent_peer {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (clear : outstandingChild h = none) {ctx} (visible : Control.scrubContext e.before = some ctx)
    (quiet : parentInstruction e = none) (step : Engine.step P e.before e.decision = .next e.after e.events) :
    Control.scrubContext e.after = Control.scrubContext e.before := by
  have dom : ProcessDomain e.before.external none := clear ▸ inv.endpoint.refined.lifetime.domain
  obtain ⟨task,found,_,_⟩ := inv.endpoint.pid1Process.task
  cases ph : task.phase <;> try (simp [Control.scrubContext,found,ph] at visible; done)
  case parked saved => exact parked_only_parent inv dom found ph step
  case user =>
    have cur : e.before.external.current = some pid1 := by
      by_cases yes : e.before.external.current = some pid1
      · exact yes
      · simp [Control.scrubContext,found,ph,yes,guard,failure,bind,Option.bind] at visible
    have selected : Control.selected e.before := ⟨cur,by simp [found,ph,Task.Phase.isUser]⟩
    have solo : Solo pid1 e.before := ⟨cur,⟨task,found,ph⟩,dom.onlyTask,dom.noExternalZombie inv.endpoint.pid1Process⟩
    have norun (i : StepInputs) (eq : e.decision = .run i) : False := by
      simp [parentInstruction,eq,selected.1,selected.2] at quiet
    obtain view | bad := solo.interleaving (fun _ _ => False) (fun i eq _ => norun i eq) step
    · have after : Control.selected e.after := by
        simpa only [Control.selected,KernelData.task?,view.tasks,view.current] using selected
      have regs : Machine.ThreadContext.capture e.after = Machine.ThreadContext.capture e.before :=
        (congrArg Machine.ThreadContext.capture view.cpu).trans rfl
      rw [Control.activeContext after.1 after.2,Control.activeContext selected.1 selected.2,regs]
    · contradiction

end ProvableZdr.Gate.Proof.CallSetup
