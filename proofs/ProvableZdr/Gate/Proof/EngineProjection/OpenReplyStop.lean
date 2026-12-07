import ProvableZdr.Gate.Proof.EngineProjection.OpenAttempt
import ProvableZdr.Gate.Proof.EngineProjection.OpenLimitSource

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open VM LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay Extra.ChildTrack Extra.KernelStop

/-- Every answer packet for the selected engine's read-only open either rejects or
completes with a normal return. This includes stack growth during the path copy. -/
theorem openSafe {h s w i q run joint b req weights loaded answers}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (image : EngineAt s run.tid)
    (rec : Recorded h i q run joint) (current : Current h i q run.tid)
    (launch : runqLaunch gateElf b req weights run loaded)
    (call : KernelData.PendingSyscall s.external run.tid) (pending : s.external.pendingSyscall? run.tid = some call)
    (number : Engine.syscallNumber call.entry.context = Open.number) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let op := Open.execute (Open.Arguments.decode raw)
  let ctx : Context := ⟨s.external,answers,[],none,profileCpu⟩
  obtain ⟨_,flags,path⟩ := (src.machine.childCalls.noWriteOpen _ image.1 call).2.2.2.2.2 number
  have request : (Open.Arguments.decode raw).toRequest = readRequest raw.arg1 raw.arg3 := by
    change Open.Request.build _ raw.arg1 raw.arg2 raw.arg3 = _
    rw [show raw.arg2 = _ from flags]
  obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
  have holds : call.task.holdsResources = true := by simp [Task.holdsResources,Task.exitWork,phase]
  obtain ⟨⟨proc,group⟩,_,⟨table,tbl⟩,fs,root⟩ := KernelFrame.task_resources src.machine.procs.choose_spec.tasks row holds
  have limit := EngineOpen.nofileAt inv src rec current launch row group
  have eof := Sub.KfFields.file7_end_of_source inv src rec current (Option.isSome_of_eq_some row) launch
  have packet := growingPacketOfRequests (ctx := ctx) (body := op)
    (Q := fun v => ReadResult run.tid call.task call.entry (.returns v))
    (fun k => Llama2c.OpenPathOk {s with external := k} raw.arg1) path (by
      intro c grown policy scope
      have atTask : c.kernel.task? run.tid = some call.task := by simpa only [KernelData.task?,grown.quiet.tasks] using row
      have caller : c.kernel.currentTask? = some call.task := by
        simp only [KernelData.currentTask?,grown.quiet.current,ctx,sel,Option.bind_some,atTask]
      obtain ⟨sp,vm,literal⟩ := policy
      have same := grown.induct_state
        (A := fun k => k.fileSystem = s.external.fileSystem ∧ k.fsContexts = s.external.fsContexts)
        ⟨rfl,rfl⟩ (by intro k id start count stack _ prior; unfold StackGrowth.grow; split <;> exact prior)
      have tabs := grown.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) (by
        intro k id start count stack _ prior
        exact prior.trans (Contracts.Attempt.sameTables_grow k id start count stack.permissions stack.kind))
      have classify := EngineOpen.attempt (e := call.entry) (mode := raw.arg3) inv src same.1 grown.quiet.host eof
        (show Llama2c.OpenPathOk {s with external := c.kernel} raw.arg1 from ⟨sp,vm,literal⟩)
        caller (grown.quiet.current.trans sel)
        (show c.kernel.currentProcess? = some proc by simpa only [KernelData.currentProcess?,caller,Option.bind_some,
          KernelData.process?,grown.quiet.processes] using group) limit vm
        (show c.kernel.currentFileTable? = some table by simpa only [KernelData.currentFileTable?,caller,Option.bind_some,
          KernelData.fileTable?,grown.quiet.tables] using tbl)
        (show c.kernel.currentFsContext? = some fs by simpa only [KernelData.currentFsContext?,caller,Option.bind_some,
          KernelData.fsContext?,same.2] using root)
        (Contracts.Attempt.noKvm_of_tables src.machine.pid1.noKvm tabs.openFiles tabs.kvm)
      unfold op Open.execute
      rw [request]
      have result := classify c rfl scope
      generalize actual : (readRequest raw.arg1 raw.arg3).execute.run c = endAt at *
      cases endAt <;> exact result)
    (fun _ _ _ _ _ _ grown policy bad top => open_path_after_retry src.machine call image.1 grown policy bad top)
  have done := finishPacketSafe (tid := run.tid) (ans := answers) (Outcome.returns <$> growingStacks op)
    src.machine.childCalls.rseq phase (pendingSignalQuiet inv src image call) (src.extra.prefixRest.noNotify _ _ row) (by
      change (match (Outcome.returns <$> growingStacks op).run ctx with | .error why => _ | .ok (out,last) => _)
      rw [StateT.run_map]
      generalize actual : (growingStacks op).run ctx = endAt at *
      cases endAt with
      | error => exact packet
      | ok pair => obtain ⟨v,last⟩ := pair; exact packet)
  rw [number] at done
  rw [transferPendingResult src call pending,number]
  change Quiet.SafeResult (match runOutcome s.external answers
      (withDriverReleaseOnReturn (Outcome.returns <$> growingStacks op)) profileCpu with
    | .error why => .ofStop (.syscall Open.number.toNat) why
    | .ok r => Engine.completeSyscall P s run.tid r)
  generalize actual : runOutcome s.external answers (withDriverReleaseOnReturn
    (Outcome.returns <$> growingStacks op)) profileCpu = endAt at *
  cases endAt <;> exact done

end ProvableZdr.Gate.Proof.EngineProjectionCases
