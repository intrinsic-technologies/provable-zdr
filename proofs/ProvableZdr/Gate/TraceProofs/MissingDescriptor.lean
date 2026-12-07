import ProvableZdr.Gate.TraceProofs.ReplyDispatch
import LinuxUserProofs.VM.Read

/-! Replay EBADF on the engine's unoccupied regular-file descriptors. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- The engine can address fd 3 or 4 before its open or after its close. -/
inductive FileDescriptorCall where
  | read | readv | seek | close

def FileDescriptorCall.number : FileDescriptorCall → BitVec 64
  | .read => Read.number
  | .readv => Readv.number
  | .seek => Lseek.number
  | .close => Close.number

private def FileDescriptorCall.body (call : FileDescriptorCall) (raw : RawArguments) : SysM Outcome :=
  match call with
  | .read => growingStacks (Read.execute (Read.Arguments.decode raw))
  | .readv => growingStacks (Readv.execute (Readv.Arguments.decode raw))
  | .seek => Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)
  | .close => Outcome.returns <$> Close.execute (Close.Arguments.decode raw)

structure MissingDescriptor (call : FileDescriptorCall) (k : KernelData) (raw : RawArguments) : Prop where
  absent : ∃ table, k.currentFileTable? = some table ∧ table.descriptors.get? (raw.arg1.setWidth 32).toNat = none
  mapped : call = .read ∨ call = .readv → k.currentSpace?.isSome = true

/-- With a missing descriptor all four handlers return before inspecting the
buffer, iovec array, requested offset or whence. They consume no input. -/
theorem missing_descriptor_execute {k raw} (call : FileDescriptorCall) (missing : MissingDescriptor call k raw)
    (noKvm : NoKvm k) (cpu : CpuInfo) (answers : List Answer) :
    Syscalls.execute k call.number raw answers cpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,k,[]⟩ else .error (.input .extra) := by
  obtain ⟨table,files,absent⟩ := missing.absent
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  have body : (call.body raw).run ctx = .ok (.returns Errno.EBADF.result,ctx) := by
    cases call with
    | close | seek =>
      simp only [FileDescriptorCall.body,ctx,Close.execute,Close.Arguments.decode,Lseek.execute,Lseek.Arguments.decode,
        getFileTable,StateT.run_map,StateT.run_bind,StateT.run_get,pure_bind,files,StateT.run_pure,
        descriptorContext_run_none k table _ _ absent] <;> rfl
    | read =>
      obtain ⟨space,selected⟩ := Option.isSome_iff_exists.mp (missing.mapped (.inl rfl))
      have ran := read_execute_run_badf (growths := some []) (cpu := cpu) k raw answers table space files selected
        (fun entry held => by rw [absent] at held; contradiction)
      exact growingStacks_run_ok _ ctx _ _ ran
    | readv =>
      obtain ⟨space,selected⟩ := Option.isSome_iff_exists.mp (missing.mapped (.inr rfl))
      have ran : (Readv.execute (Readv.Arguments.decode raw)).run {ctx with failedGrowths := some []} =
          .ok (.returns Errno.EBADF.result,{ctx with failedGrowths := some []}) := by
        simp only [ctx,Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
          StateT.run_get,pure_bind,files,selected,StateT.run_pure,descriptorContext_run_none k table _ _ absent]
        rfl
      exact growingStacks_run_ok _ ctx _ _ ran
  have wraps : Syscalls.execute k call.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (call.body raw)) cpu := by cases call <;> rfl
  have present : k.currentTask?.isSome = true := by
    cases lookup : k.currentTask? with
    | none => simp [KernelData.currentFileTable?,lookup] at files
    | some _ => rfl
  exact wraps.trans (runOutcome_release_rest k k answers answers _ _ body noKvm.allKvmReferenced present)

/-- An accepted joint reply on a missing descriptor replays with the same
empty packet and EBADF return, with no change to either sink. -/
theorem pair_missing_descriptor {j s tid jt st e answers left right finish events}
    (joint : StartupCall.Pending j tid jt e) (solo : StartupCall.Pending s tid st e)
    (call : FileDescriptorCall) (number : e.context.get .rax &&& 0xffffffff = call.number)
    (jl : MissingDescriptor call j.external (Engine.syscallArguments e.context))
    (sl : MissingDescriptor call s.external (Engine.syscallArguments e.context))
    (before : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    answers = [] ∧ events = [] ∧ finish = replyAfter j tid j.external jt e Errno.EBADF.result ∧
      let next := replyAfter s tid s.external st e Errno.EBADF.result
      Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep tid left right ⟨j,.reply answers,finish,events⟩ ⟨s,.reply answers,next,events⟩ ∧
      ThreadContext.capture finish = ThreadContext.capture next := by
  by_cases empty : answers = []
  · have ret {m t} (site : StartupCall.Pending m tid t e)
        (missing : MissingDescriptor call m.external (Engine.syscallArguments e.context)) :
        ReturningReply m tid e answers m.external t e Errno.EBADF.result [] := by
      refine ⟨?_,site.current,site.found,site.phase,site.quiet,site.refresh,areasKept_of_memory rfl rfl⟩
      rw [number,missing_descriptor_execute call missing site.kvm profileCpu,ite_eq_left empty]
    obtain ⟨hj,hs,observed,regs⟩ := pair_returning_reply
      (show PendingEntry j tid jt e from ⟨joint.current,joint.found,joint.phase,joint.filters⟩)
      (show PendingEntry s tid st e from ⟨solo.current,solo.found,solo.phase,solo.filters⟩)
      (ret joint jl) (ret solo sl) (by decide) before before
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (hj.symm.trans actual)
    exact ⟨empty,rfl,rfl,hs,observed,regs⟩
  · obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of joint.current joint.found joint.phase
    simp only [Engine.step,joint.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      pending,Engine.replySyscall,Engine.seccompVerdict,task,joint.filters,entry,syscallNumber_eq,number,
      missing_descriptor_execute call jl joint.kvm profileCpu,ite_eq_right empty] at actual
    contradiction

end ProvableZdr.Gate.FrameProofs
