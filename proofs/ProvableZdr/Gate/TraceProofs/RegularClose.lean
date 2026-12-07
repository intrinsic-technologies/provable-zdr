import ProvableZdr.Gate.TraceProofs.ParentClose
import ProvableZdr.Gate.TraceProofs.ReplyDispatch
import ProvableZdr.Gate.LinuxLemmas.Close

/-! Pair a close on a regular engine file while preserving its output pipe. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM

/-- The current descriptor names a filesystem inode; the retained open description
targets the sink. Its open-file ID can differ between the joint and solo machines. -/
structure CloseFileSite (k : KernelData) (raw : RawArguments) (sink : PipeId) where
  table : FileTable
  entry : DescriptorEntry
  file : OpenFile
  inode : FileId
  files : k.currentFileTable? = some table
  descriptor : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry
  openFile : k.openFiles.openFiles.get? entry.openFileId = some file
  target : file.target = .file inode
  retained : ∃ id f, k.openFiles.openFiles.get? id = some f ∧ f.target = .pipe sink

private theorem close_file_quiet {k raw sink} (f : CloseFileSite k raw sink) (task : Task) :
    QuietCloseFile (k.modifyFileTable task.fileTable (·.erase (raw.arg1.setWidth 32).toNat)) f.entry.openFileId := by
  constructor
  · intro other present pipe target _
    change k.openFiles.openFiles.get? f.entry.openFileId = some other at present
    obtain rfl := Option.some.inj (f.openFile.symm.trans present)
    rw [f.target] at target
    contradiction
  · intro other present socket target
    change k.openFiles.openFiles.get? f.entry.openFileId = some other at present
    obtain rfl := Option.some.inj (f.openFile.symm.trans present)
    rw [f.target] at target
    contradiction

private theorem retained_close {k raw sink} (f : CloseFileSite k raw sink) (task : Task) (hk : NoKvm k) :
    (closeKernel k task (raw.arg1.setWidth 32).toNat f.entry.openFileId).pipe? sink = k.pipe? sink := by
  obtain ⟨id,pipe,found,target⟩ := f.retained
  have different : f.entry.openFileId ≠ id := by
    intro eq
    rw [← eq,f.openFile] at found
    obtain rfl := Option.some.inj found
    rw [f.target] at target
    contradiction
  exact (closeKernel_keeps_open hk task _ different found (by simp [target,OpenTarget.testEpoll])).2 sink target

/-- For any packet, the admitted regular-file close uses exactly one zero value. -/
theorem close_file_packet {k raw sink tid t e} (pending : StartupCall.Pending k tid t e)
    (f : CloseFileSite k.external raw sink) (answers : List Answer) :
    let out := closeKernel k.external t (raw.arg1.setWidth 32).toNat f.entry.openFileId
    if answers = [.value 0] then Syscalls.execute k.external Close.number raw answers profileCpu = .ok ⟨.returns 0,out,[]⟩
    else ∃ why, Syscalls.execute k.external Close.number raw answers profileCpu = .error (.input why) := by
  let fd := (raw.arg1.setWidth 32).toNat
  let out := closeKernel k.external t fd f.entry.openFileId
  have caller : k.external.currentTask? = some t := by simp [KernelData.currentTask?,pending.current,pending.found]
  have quiet := close_file_quiet f t
  have released := quietClose_release quiet
  have releasedE := KernelData.releaseOpenFileCheckedE_of_ok released
  rw [KernelData.releaseOutputs_of_sockets
    (before := k.external.modifyFileTable t.fileTable (·.erase (raw.arg1.setWidth 32).toNat))
    (closeKernel_releaseKept pending.kvm t _ _).sockets] at releasedE
  obtain ⟨cur,tasks,_,_,kvm⟩ := closeKernel_kept pending.kvm t fd f.entry.openFileId
  have present : out.currentTask?.isSome = true := by
    simp only [KernelData.currentTask?,out,cur,pending.current,Option.bind_some,KernelData.task?,tasks]
    change (k.external.task? tid).isSome = true
    rw [pending.found]; rfl
  let handler := Outcome.returns <$> Close.execute (Close.Arguments.decode raw)
  have body (packet : List Answer) :
      handler.run ⟨k.external, packet, [], none, profileCpu⟩ =
        match packet with
        | [] => .error (.input .missing)
        | .value 0 :: rest => .ok (.returns 0,⟨out,rest,[],none,profileCpu⟩)
        | _ => .error (.input .invalid) := by
    have getFD := descriptorContext_run k.external f.table (raw.arg1.setWidth 32).toNat f.entry f.file
      ⟨k.external,packet,[],none,profileCpu⟩ f.descriptor f.openFile
    simp only [handler,Close.execute_eq,Close.executeE,Close.Arguments.decode,getFileTable,StateT.run_map,
      StateT.run_bind,StateT.run_get,pure_bind,f.files,StateT.run_pure,getFD]
    simp only [getCurrentTask,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,
      StateT.get,caller,pure,StateT.pure,Except.pure,Except.bind,quiet.gap]
    simp only [Close.Choice.read,readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
      set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,Functor.map,applyEffect,setKernel,
      modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,Close.effectE,releasedE,liftM,monadLift,
      MonadLift.monadLift,StateT.lift]
    cases packet with
    | nil => rfl
    | cons a xs => cases a with
      | value n => cases n <;> rfl
      | _ => rfl
  change if answers = [.value 0] then runOutcome k.external answers (withDriverReleaseOnReturn handler) profileCpu = _
    else ∃ _, runOutcome k.external answers (withDriverReleaseOnReturn handler) profileCpu = _
  cases answers with
  | nil => exact ⟨.missing,runOutcome_release_error _ _ _ _ (body [])⟩
  | cons a rest =>
    by_cases ok : a = .value 0
    · subst a
      have done := runOutcome_release_rest _ out (.value 0 :: rest) rest _ _ (body (.value 0 :: rest))
        kvm.allKvmReferenced present
      cases rest with
      | nil => exact done
      | cons _ _ => exact ⟨.extra,done⟩
    · have bad : handler.run ⟨k.external,a :: rest,[],none,profileCpu⟩ = .error (.input .invalid) := by
        rw [body]
        cases a with
        | value n => cases n <;> simp_all
        | _ => rfl
      simp only [List.cons.injEq,ok,false_and,ite_false]
      exact ⟨.invalid,runOutcome_release_error _ _ _ _ bad⟩

/-- Both closes erase their own descriptor and conditionally release the underlying
description. Each kernel retains its original optional sink-pipe lookup. The accepted joint packet
and the returned register state therefore work for the solo task as well. -/
theorem pair_regular_close {j s tid jt st e answers left right finish events}
    (joint : StartupCall.Pending j tid jt e) (solo : StartupCall.Pending s tid st e)
    (number : e.context.get .rax &&& 0xffffffff = Close.number)
    (jl : CloseFileSite j.external (Engine.syscallArguments e.context) left)
    (sl : CloseFileSite s.external (Engine.syscallArguments e.context) right)
    (before : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    answers = [.value 0] ∧ events = [] ∧
      let fd := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
      let jk := closeKernel j.external jt fd jl.entry.openFileId
      let sk := closeKernel s.external st fd sl.entry.openFileId
      let next := replyAfter s tid sk st e 0
      finish = replyAfter j tid jk jt e 0 ∧ Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep tid left right ⟨j,.reply answers,finish,events⟩ ⟨s,.reply answers,next,events⟩ ∧
      ThreadContext.capture finish = ThreadContext.capture next := by
  have packet := close_file_packet joint jl answers
  by_cases enabled : answers = [.value 0]
  · have ret {m t sink} (site : StartupCall.Pending m tid t e)
        (f : CloseFileSite m.external (Engine.syscallArguments e.context) sink) :
        ReturningReply m tid e answers (closeKernel m.external t
          ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat f.entry.openFileId) t e 0 [] := by
      obtain ⟨cur,tasks,spaces,bytes,_⟩ := closeKernel_kept site.kvm t
        ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat f.entry.openFileId
      refine ⟨?_,cur.trans site.current,?_,site.phase,site.quiet,site.refresh,areasKept_of_memory spaces bytes⟩
      · rw [number]
        simpa only [enabled,ite_true] using close_file_packet site f answers
      · simpa only [KernelData.task?,tasks] using site.found
    obtain ⟨hj,hs,observation,registers⟩ := pair_returning_reply
      (show PendingEntry j tid jt e from ⟨joint.current,joint.found,joint.phase,joint.filters⟩)
      (show PendingEntry s tid st e from ⟨solo.current,solo.found,solo.phase,solo.filters⟩)
      (ret joint jl) (ret solo sl) (by decide) before (by
        simpa only [Llama2c.pipeBytes,retained_close jl jt joint.kvm,retained_close sl st solo.kvm] using before)
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (hj.symm.trans actual)
    exact ⟨enabled,rfl,rfl,hs,observation,registers⟩
  · simp only [enabled,ite_false] at packet
    obtain ⟨why,rejected⟩ := packet
    obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of joint.current joint.found joint.phase
    simp only [Engine.step,joint.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      pending,Engine.replySyscall,Engine.seccompVerdict,task,joint.filters,entry,syscallNumber_eq,number,
      rejected] at actual
    contradiction

end ProvableZdr.Gate.FrameProofs
