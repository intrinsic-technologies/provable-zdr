import ProvableZdr.Gate.TraceProofs.PrefixReplies
import ProvableZdr.Gate.TraceProofs.ChildReplySite
import ProvableZdr.Gate.Proof.Files.OpenExecution
import LinuxUserProofs.VM.GrowingStacks
import LinuxUserProofs.VM.SyscallCommon

/-! # The standalone `open` finds its filesystem context

The engine's `open` reads its caller's task, process, descriptor limit, address space, descriptor
table and filesystem context before it reads any answer (`Open.Resources.read`). A missing row
stops the call as an invariant violation or a gap, never as a refused reply, so the step on any
reply is `brokenInvariant` or `gap`. The finite-prefix theorem excludes both after every live
admitted standalone prefix (`no_stop_after_prefix`). So at a pending standalone `open` the current
task's filesystem context exists. No handler frame is involved. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM

private theorem missing_not_input (fact : MissingFact) (e : ReplyError) : fact.stop ≠ .input e := by
  unfold MissingFact.stop
  split <;> nofun

/-- `Open.Resources.read` stops only on a missing row: an invariant violation or a gap. -/
theorem open_resources_stop {ctx : Context} {stop : Stop} (ran : Open.Resources.read.run ctx = .error stop)
    (e : ReplyError) : stop ≠ .input e := by
  intro same
  subst same
  unfold Open.Resources.read getCurrentTask getProcess getAddressSpace getFileTable getFsContext at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases task : ctx.kernel.currentTask? with
  | none => rw [task] at ran; cases ran
  | some t =>
    rw [task] at ran
    cases proc : ctx.kernel.currentProcess? with
    | none => simp only [StateT.run_pure,pure_bind,proc] at ran; cases ran
    | some pr =>
      simp only [StateT.run_pure,pure_bind,proc,Recorded.require,liftRequire] at ran
      cases limit : (Open.nofileLimit pr).requireExcept .openNofile with
      | error err =>
        rw [limit] at ran
        exact missing_not_input err e (Except.error.inj ran)
      | ok lim =>
        rw [limit] at ran
        cases space : ctx.kernel.currentSpace? <;>
          simp only [StateT.run_pure,pure_bind,space] at ran
        · cases ran
        cases table : ctx.kernel.currentFileTable? <;>
          simp only [StateT.run_pure,pure_bind,table] at ran
        · cases ran
        cases fs : ctx.kernel.currentFsContext? <;>
          simp only [StateT.run_pure,pure_bind,fs] at ran
        · cases ran
        · cases ran

/-- An `open` whose caller has no filesystem context stops without a refused reply. -/
theorem open_execute_stop {k : KernelData} (fs : k.currentFsContext? = none) (raw : RawArguments)
    (answers : List Answer) (cpu : CpuInfo) :
    ∃ stop, (∀ e, stop ≠ .input e) ∧ Syscalls.execute k Open.number raw answers cpu = .error stop := by
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  cases read : Open.Resources.read.run ctx with
  | ok pair =>
    obtain ⟨_,_,_,_,_,_,_,found⟩ := Files.open_resources_of_ok (ctx := ctx) (last := pair.2) (rs := pair.1) read
    nomatch fs.symm.trans found
  | error stop =>
    have body : (Open.execute (Open.Arguments.decode raw)).run ctx = .error stop := by
      unfold Open.execute Open.Request.execute
      simp only [StateT.run_bind,StateT.run_get,pure_bind,read]
      rfl
    have grown := growingStacks_run_error (Open.execute (Open.Arguments.decode raw)) ⟨k,answers,[],none,cpu⟩ stop body
      (fun space start count remaining => open_resources_stop read _)
    refine ⟨stop,open_resources_stop read,?_⟩
    exact runOutcome_release_error k answers (Outcome.returns <$> growingStacks (Open.execute (Open.Arguments.decode raw))) _
      (by simp only [StateT.run_map,grown]; rfl)

/-- At a pending standalone `open` after a live admitted prefix, the caller's filesystem
context exists: a missing one would make every reply a broken invariant or a gap. -/
theorem soloOpenFs {loaded s : KernelState} {tid ports past t e}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) (site : StartupCall.Pending s tid t e)
    (nr : Engine.syscallNumber e.context = Open.number) :
    ∃ c, s.external.currentFsContext? = some c := by
  cases fs : s.external.currentFsContext? with
  | some c => exact ⟨c,rfl⟩
  | none =>
    exfalso
    obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of site.current site.found site.phase
    obtain ⟨stop,quiet,ran⟩ := open_execute_stop fs (Engine.syscallArguments e.context) [] (Engine.cpuInfo P)
    have step : Engine.step P s (.reply []) = .ofStop (.syscall Open.number.toNat) stop := by
      simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
        Engine.replySyscall,Engine.seccompVerdict,task,site.filters,entry,nr,ran]
    obtain ⟨gap,broken⟩ := no_stop_after_prefix safe hist live (.reply [])
    cases stop with
    | input x => exact quiet x rfl
    | unsupported => exact gap _ step
    | gap reason => exact gap _ step
    | environment reason => exact gap _ step
    | invariant reason => exact broken _ step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
