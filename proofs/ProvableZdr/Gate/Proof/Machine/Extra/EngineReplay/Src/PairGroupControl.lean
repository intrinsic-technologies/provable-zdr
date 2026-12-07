import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvHandlers
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietReplyChild
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.TraceProofs.PrefixReplies

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.PairControl
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A setter frame preserves both predicates in the projection's definition of a live group. -/
theorem alive {j finish : KernelState} {tid} (f : SetterFrame j.external finish.external)
    (h : Unkilled j tid) : Unkilled finish tid := by
  unfold Unkilled at h ⊢
  obtain ⟨p,found⟩ : ∃ p, j.external.process? tid.toProcessId = some p := by
    cases found : j.external.process? tid.toProcessId with
    | none => simp [found] at h
    | some p => exact ⟨p,rfl⟩
  have group := f.processes tid.toProcessId
  rw [found,Option.map_some] at group
  obtain ⟨after,lookup,same⟩ := Option.map_eq_some_iff.mp group
  obtain ⟨_,status,leader⟩ : after.sharedPending = p.sharedPending ∧ after.groupExit = p.groupExit ∧
      after.leaderExitStatus = p.leaderExitStatus := by simpa only [processSignalView,Prod.mk.injEq] using same
  simpa only [lookup,found,Option.any_some,Procs.exit_isNone,status,leader] using h

theorem ordinary {h j w answers finish events tid t e} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (site : StartupCall.Pending j tid t e)
    (allowed : (Engine.syscallNumber e.context).toNat ∈ Llama2c.allowedNumbers)
    (other : (Engine.syscallNumber e.context).toNat ≠ Llama2c.SYS_exit_group)
    (before : Unkilled j tid) (step : Engine.step P j (.reply answers) = .next finish events)
    (raw : ∀ r, Syscalls.execute j.external (Engine.syscallNumber e.context)
      (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) = .ok r → SetterFrame j.external r.kernel) :
    Ladder.exitStatus? events = none ∧ Unkilled finish tid ∧
      ∀ t, finish.external.task? tid = some t → t.exitWork = none := by
  let je : PendingEntry j tid t e := ⟨site.current,site.found,site.phase,site.filters⟩
  obtain ⟨r,exec,_⟩ := je.accepted step
  obtain ⟨call,pending,task,saved⟩ := pendingSyscall?_of site.current site.found site.phase
  have ran : Syscalls.execute j.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    simpa only [saved,VM.syscallNumber_eq] using exec
  have done_ : Engine.completeSyscall P j tid r = .next finish events := by
    simpa only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      pending,Engine.replySyscall,Engine.seccompVerdict,ran,task,site.filters] using step
  obtain ⟨⟨_,ready,nr⟩,noExec⟩ := KernelFrame.handlerKept src.machine pending ran
  have eventsEq := completionEvents ready nr done_
  have silent := KfSigkill.handlerExitFree call inv src.machine pending (saved ▸ other) ran
  have clean : Ladder.exitStatus? events = none := by
    rw [eventsEq]
    apply List.findSome?_eq_none_iff.mpr
    intro ev mem
    cases ev <;> first | rfl | exact (silent _ _ mem).elim
  have frame := raw r (saved ▸ ran)
  have finishFrame : SetterFrame j.external finish.external := by
    cases o : r.outcome with
    | returns v =>
      apply frame.quiet_completion o _ done_
      cases row : r.kernel.task? tid with
      | none => rfl
      | some t' =>
        obtain ⟨old,prior,_,_,quiet⟩ := (Sub.KfChild.RowFrame.of_setter frame).tasks tid t' row
        cases Option.some.inj (prior.symm.trans site.found)
        simp [← quiet,site.quiet]
    | blocked =>
      obtain ⟨procs,rows⟩ := completeSyscall_blocked_signalView o done_
      have groups : finish.external.processes = r.kernel.processes := congrArg Prod.fst procs
      exact frame.trans ⟨rows,fun q => by simp only [KernelData.process?,groups]⟩
    | exits => exact (completeSyscall_exits o done_).1 ▸ frame
    | restores c fp => exact (nr c fp o).elim
    | executes ip stack =>
      have n := Sub.KfChild.executes_59 src.machine pending ran o
      rw [saved] at n
      have denied : (59 : BitVec 64).toNat ∉ Llama2c.allowedNumbers := by decide
      exact (denied (by simpa only [n] using allowed)).elim
  refine ⟨clean,alive finishFrame before,?_⟩
  intro t' row
  obtain ⟨old,prior,_,eq,_⟩ := (Sub.KfChild.RowFrame.of_setter finishFrame).tasks tid t' row
  cases Option.some.inj (prior.symm.trans site.found)
  rw [← eq,Task.exitWork,site.phase]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.PairControl
