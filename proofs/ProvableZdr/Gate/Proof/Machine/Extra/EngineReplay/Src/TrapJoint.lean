import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TrapRows
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

theorem jointTrapResult {h s mid u i tid fault es} (src : SourceFacts h s)
    (jr : KernelData.UserExecution s.external tid) (sel : s.external.userExecution? tid = some jr)
    (child : tid ≠ pid1) (engine : childExecutable s tid = some 4)
    (ran : Attempt.run P s jr i = .trap fault mid) (step : Engine.step P s (.run i) = .next u es) :
    es = [.trap tid fault] ∧ (∀ t, u.external.task? tid = some t → t.exitWork ≠ none) ∧
      Delivery tid ⟨s,.run i,u,es⟩ = false := by
  have mi := src.machine
  have row := TaskAt.lookup jr.toTaskAt
  have user := Procs.user_of_isUser jr.user
  have alive := src.extra.replay.unkilled child row (by simp [Task.exitWork,user]) engine (by simp [user])
  obtain ⟨t,found,phase⟩ := Procs.attempt_trap_phase i jr ran
  obtain ⟨ref,lookup,task⟩ := taskAt?_of_task? found
  have accepted : Engine.trapped P mid ref fault i.failingFrameGrowths = .next u es := by
    simpa [Engine.step,jr.selected,sel,ran,lookup] using step
  obtain ⟨_,groups,rows⟩ := Files.attempt_processes generatedPlatformFrame i jr (.inr (.inr ⟨_,ran⟩))
  obtain ⟨_,facts⟩ := mi.procs
  have parents := rows pid1
  obtain ⟨init,atInit,root,_,_⟩ := mi.pid1.pid1Process.task
  rw [atInit] at parents
  obtain ⟨top,topRow,pr⟩ := Option.map_eq_some_iff.mp parents
  have ident := rows tid
  rw [TaskAt.lookup ref,row] at ident
  have leader := (Option.some.inj ident).trans (facts.leaders _ _ row)
  obtain ⟨p,was⟩ := Procs.row_process facts.tasks row
  have group : mid.external.process? ref.task.process = some p := by
    simpa only [KernelData.process?,groups,Option.some.inj ident] using was
  have different : ref.task.process ≠ .namespaceInit := by
    rw [leader]
    intro eq; apply child; cases tid; cases eq; rfl
  obtain ⟨covered,sig,signal⟩ := Extra.ChildTrack.trap_signal_of_next jr ran ref step
  have defaultHandler := forcedHandler_of_disposition (task := ref.task) (mi.defaultActions _ _ was sig)
  obtain ⟨model,_,_,notKill⟩ := unhandled_child_trap ref fault _ group different
    (Procs.fatal_has_peer topRow (pr.trans root) different) (by simp [ProcessId.requireNotGlobalInit,different])
    covered signal defaultHandler
  obtain ⟨state,events⟩ := Step.Result.next.inj (accepted.symm.trans model)
  obtain ⟨after,w,hit,ex,_⟩ := Extra.ChildTrack.trap_exits mi jr sel ran step
  refine ⟨events,fun v seen => ?_,?_⟩
  · cases Option.some.inj (hit.symm.trans seen)
    simp [Task.exitWork,ex]
  · have atPid : s.external.process? tid.toProcessId = some p := (facts.leaders _ _ row) ▸ was
    simp [Unkilled,atPid] at alive
    have midPid : mid.external.process? tid.toProcessId = some p := leader ▸ group
    have before : (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill) tid mid = false := by
      rw [skipped_dying]
      simp [midPid,found,Task.exitWork,phase,alive.1.1,alive.1.2]
    have afterState := staged_no_first_sigkill (u := u) tid midPid (.killed sig true) (mid.external.threadsInOrder tid.toProcessId)
      (by rw [state]; simp [leader]) before (by change (sig == Signal.SIGKILL) = false; simp [notKill])
    rw [events,Contracts.Attempt.deliveredKill_def]
    change (_ && ((privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill) tid u || false)) = false
    change (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill) tid u = false at afterState
    rw [afterState]; simp

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
