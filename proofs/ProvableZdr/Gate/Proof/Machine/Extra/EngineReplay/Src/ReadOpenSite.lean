import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadOpenCarry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM

theorem currentBeforeRun {k u : KernelData} (edits : KernelFrame.RunEdits k u)
    {tid} (selected : u.current = some tid) : k.current = some tid := by
  induction edits with
  | generated g =>
    obtain ⟨back,unchanged | ⟨who,t,trap,_,_,_,changed⟩⟩ := g.changes
    · simpa only [unchanged] using selected
    · simpa only [changed,KernelData.setTask] using selected
  | repair repair =>
    unfold Attempt.repairWrite? at repair
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repair
    obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repair
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    simpa [KernelData.modifyTask,KernelData.modifySpace,KernelData.mapFreshPages,KernelData.allocateZeroed,KernelData.allocate] using selected
  | growth growth =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some growth
    unfold StackGrowth.grow at selected
    split at selected <;> simpa [KernelData.modifyTask,KernelData.modifySpace,KernelData.mapFreshPages,KernelData.allocateZeroed,KernelData.allocate] using selected
  | syscall => exact selected
  | groupExit => cases selected
  | trans _ _ first second => exact first (second selected)

/-- An actual archived instruction ending with an engine selected has an eventless
reply and started in the engine's live user phase. The only accepted trap stages
group exit, which clears the selected task. -/
theorem liveRunSource {j u : KernelState} {i es tid}
    (mi : MachineInv j) (step : Engine.step P j (.run i) = .next u es) (selected : u.external.current = some tid) :
    es = [] ∧ ∃ t, j.external.task? tid = some t ∧ t.exitWork = none := by
  have cur := currentBeforeRun (KernelFrame.run_edits mi step) selected
  simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
  cases found : j.external.userExecution? tid with
  | none => rw [found] at step; contradiction
  | some user =>
    have live : user.task.exitWork = none := by
      have phase : user.task.phase.isUser = true := user.user
      cases which : user.task.phase <;> simp [Task.exitWork,which] <;> simp [Task.Phase.isUser,which] at phase
    refine ⟨?_,_,TaskAt.lookup user.toTaskAt,live⟩
    simp only [found] at step
    cases ran : Attempt.run P j user i with
    | completed after => rw [ran] at step; cases step; rfl
    | syscall after =>
      simp only [ran] at step
      cases atTid : after.external.userExecution? tid <;> rw [atTid] at step <;> cases step
      rfl
    | trap trap mid =>
      simp only [ran] at step
      cases atTid : mid.external.taskAt? tid with
      | none => rw [atTid] at step; contradiction
      | some ref =>
        rw [atTid] at step
        obtain ⟨_,_,_,_,rfl⟩ := accepted_trap_groupExit mi user ran ref step
        cases selected
    | reject | gap => rw [ran] at step; contradiction

/-- The archive producer only has to supply the relational observations at an
already recorded live task. H0 transports them across its run and network origins. -/
theorem liveSiteExtraFromArchive {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (archived : ∀ {x y t}, RecordedReplySource run loaded x y → x.external.task? run.tid = some t →
      t.exitWork = none → ReadOpenCarry run x y) : LiveSiteExtra run loaded j s := by
  apply liveSiteExtraOfCarry site
  have current := site.joint.current
  have found := site.joint.found
  have live : jt.exitWork = none := by simp [Task.exitWork,site.joint.phase]
  cases site.origin with
  | source rec => exact archived rec found live
  | afterNetwork rec step =>
    have before := (network_child_tables step).1
    exact carryAfterNetwork (archived rec (by simpa only [KernelData.task?,before] using found) live) step
  | @afterRun x y input finish next es rec js ss =>
    have mi : MachineInv x := by obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := rec; exact src.machine
    obtain ⟨rfl,t,old,work⟩ := liveRunSource mi js current
    exact carryAfterEventlessRuns (archived rec old work) js ss

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
