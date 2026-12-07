import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignal
import ProvableZdr.Gate.Proof.Machine.RunTrap

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

theorem user_execution_lookup {s : KernelData} {tid} (owner : KernelData.UserExecution s tid) :
    s.userExecution? tid = some owner := by
  obtain ⟨actual,lookup,_⟩ := userExecution?_of owner.selected (TaskAt.lookup owner.toTaskAt)
    (Procs.user_of_isUser owner.user) owner.spacePresent
  have same : actual = owner := by
    rcases actual with ⟨⟨_⟩,_,_,_⟩
    rcases owner with ⟨⟨_⟩,_,_,_⟩
    rfl
  exact same ▸ lookup

/-- Reaching any target on the trapped instruction forces both tests
performed by the kernel before it can deliver the trap. -/
theorem trap_signal_of_next {s mid u : KernelState} {tid i fault es}
    (owner : KernelData.UserExecution s.external tid) (ran : Attempt.run P s owner i = .trap fault mid)
    (ref : KernelData.TaskAt mid.external tid) (step : Engine.step P s (.run i) = .next u es) :
    Signal.pastEndGap mid.external ref.task fault = false ∧
      ∃ sig, (if Signal.pastEndFault mid.external ref.task fault then some Signal.SIGBUS
        else Signal.trapSignal fault mid) = some sig := by
  have selected := user_execution_lookup owner
  obtain ⟨actual,lookup,_⟩ := taskAt?_of_task? (TaskAt.lookup ref)
  have same : actual = ref := by cases actual; cases ref; rfl
  have stopped : mid.external.taskAt? tid = some ref := same ▸ lookup
  have accepted : Engine.trapped P mid ref fault i.failingFrameGrowths = .next u es := by
    simpa [Engine.step,owner.selected,selected,ran,stopped] using step
  cases proc : mid.external.process? ref.task.process with
  | none => simp [Engine.trapped,proc] at accepted
  | some group =>
    cases ambiguous : Signal.pastEndGap mid.external ref.task fault with
    | true => simp [Engine.trapped,proc,ambiguous] at accepted
    | false =>
      cases sig : (if Signal.pastEndFault mid.external ref.task fault then some Signal.SIGBUS else Signal.trapSignal fault mid) with
      | none => simp [Engine.trapped,proc,ambiguous,sig] at accepted
      | some n => exact ⟨rfl,n,rfl⟩

/-- An accepted synchronous trap starts cleanup on the selected task.
The instruction may have repaired a write or grown the stack before trapping. -/
theorem trap_exits {s mid u : KernelState} {i tid fault es} (mi : MachineInv s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (ran : Attempt.run P s ref i = .trap fault mid) (step : Engine.step P s (.run i) = .next u es) :
    ExitingAfterSignal u.external tid := by
  obtain ⟨t,found,phase⟩ := Procs.attempt_trap_phase i ref ran
  obtain ⟨stopped,lookup,task⟩ := taskAt?_of_task? found
  have accepted : Engine.trapped P mid stopped fault i.failingFrameGrowths = .next u es := by
    simpa [Engine.step,ref.selected,user,ran,lookup] using step
  obtain ⟨proc,signal,_,_,rfl⟩ := accepted_trap_groupExit mi ref ran stopped accepted
  obtain ⟨_,_,rows⟩ := Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i ref (.inr (.inr ⟨fault,ran⟩))
  obtain ⟨_,before⟩ := mi.procs
  have leaders : Procs.TaskLeaders mid.external := by
    intro id new after
    have same := rows id
    rw [after] at same
    obtain ⟨old,prior,group⟩ := Option.map_eq_some_iff.mp same.symm
    exact group.symm.trans (before.leaders id old prior)
  apply exiting_group_member proc (.killed signal true) leaders (Option.get_mem stopped.present)
  exact .inr ⟨fault,(congrArg Task.phase task).trans phase⟩

/-- A gate child taking an accepted terminal trap leaves its own setup or
reporter phase at that edge. A fault in the installed engine has its own
exit cause. -/
theorem track_child_trap {h s w u es tid i fault mid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (ran : Attempt.run P s ref i = .trap fault mid)
    (step : Engine.step P s (.run i) = .next u es) : ChildTrack rules (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨task,work,found,phase,_⟩ := trap_exits mi ref user ran step
  have exited : ∃ t w, u.external.task? tid = some t ∧ t.phase = .exiting w := ⟨task,work,found,phase⟩
  have dormant : taskResume? u tid = none := by simp [taskResume?,found,phase]
  have never {p} : BlockedAt u tid p := by
    intro t e wait also blocked
    cases Option.some.inj (found.symm.trans also)
    cases phase.symm.trans blocked
  apply track_child_run inv mi machines past old other ref step
  intro pre f tail p ph v birth before mf prior walk
  cases ph with
  | setup j | reporter j => exact ⟨.killed,trivial,⟨exited,fun _ => never⟩,dormant⟩
  | engine => exact ⟨.engineExit,trivial,⟨exited,fun _ => never⟩,dormant⟩
  | retired => cases walk.last.2.symm.trans (TaskAt.lookup ref.toTaskAt)
  | engineExit | reporterExit | loaderDeath | killed => cases walk.last.2.symm.trans (resume_live ref)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
