import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.DirectPrefix
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Fwrite
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Timers

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Stdio Img WriteRequest Composition

/-- The accepted writev and the native fwrite return carry the same literal
    vector and reply. The returned store includes expiries over the epilogues. -/
structure DirectReturned {K : Knows} (L : Lifting image K) (p len : BitVec 64) (c writer : Call) (tid : Tid)
    (id : PipeId) (stack : List (Frame KernelData)) (before : KernelState) (answers : List Syscalls.Answer) (out : CFG.Output Value KernelData Reg.count) : Prop where
  abi : c.Returns out
  vector : entries writer = [⟨p.toNat,len.toNat⟩]
  packet : ∃ e task, before.external.task? tid=some task ∧ task.phase=.syscall e ∧
    pipeNumber e=Spec.Llama2c.SYS_writev ∧ (pipeArgs e).arg1=2 ∧
    (pipeArgs e).arg2=iovAddr writer ∧ (pipeArgs e).arg3=iovCount writer
  buffers : ∃ sp, Buffers writer before.external sp (outputBytes writer)
  reply : ∃ (y z : LinuxUserProofs.VM.State image), ∃ raw kernel w mid, y.machine = before ∧
    CallReturns L y answers tid "__stdio_write" 12 (Fwrite.frames stack)
      (Fn.__stdio_write.b12 place___stdio_write) kernel w z ∧
    PipeWrite.Post writer 2 id tid before raw kernel z.machine.external w mid ∧
    word out.values 0 = Fwrite.resultItems c (word mid.values 0) ∧
    TimersExpired mid.store out.store
  timers : ReachableTimersQuiet {before with external := out.store} tid

/-- A direct write to stderr resumes the caller's actual block after fwrite
    returns, with the same reply history for both native epilogues. -/
theorem directReplySegment {K : Knows} {L : Lifting image K} {tid : Tid} {id : PipeId}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {c core writer : Call} {sp v regs p len} (stack : List (Frame KernelData))
    (fn : Sym) (label : Nat) (body : Body KernelData) (outer : List (Frame KernelData))
    (atWriter : DirectWriterAt p len c core writer)
    (pop : ∀ o : CFG.Output Value KernelData Reg.count, c.Returns o → Thread.ret image stack o =
      .next ⟨fn,label,0,⟨o.values,body,o.store⟩,outer⟩)
    (frame : PipeWrite.FwriteFrame c core writer) (src : Source writer sp) (scratch : Scratch writer)
    (env : PipeWrite.Environment writer 2 id)
    (quiet : ∀ s : KernelState, ReachableTimersQuiet {s with external := writer.mem} tid)
    (sys : (WriteRequest.block 11 Fn.__stdio_write.b11 v (prepared writer)
        (Fwrite.frames stack)).blockStep image =
      .kernel regs (prepared writer) (.block "__stdio_write" 11 12
        (Fwrite.frames stack)))
    (req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer + count writer) regs) :
    CallsSegment L tid obs (fun log t => ∃ before answers out,
      log = acc ++ obs before (.reply answers) ∧ DirectReturned L p len c writer tid id stack before answers out ∧
      t = ⟨fn,label,0,⟨out.values,body,out.store⟩,outer⟩)
      (57+2) acc (WriteRequest.block 11 Fn.__stdio_write.b11 v (prepared writer)
        (Fwrite.frames stack)) := by
  apply CallsInvariant.inlineSyscall WriteRequest.syscallSite (·=regs)
  · intro k _
    refine ⟨regs,rfl,KernelStep.instruction WriteRequest.syscallSite ?_⟩
    change (WriteRequest.block 11 Fn.__stdio_write.b11 v k (Fwrite.frames stack)).blockStep image = _
    rw [Thread.blockStep_enter WriteRequest.lookup] at sys ⊢
    change Thread.Outcome.kernel _ _ _ = Thread.Outcome.kernel _ _ _ at sys
    rw [←(Thread.Outcome.kernel.inj sys).1]
    rfl
  · intro raw same y captured k call
    subst raw
    have capturedReq := req.capture call.number call.live
    obtain ⟨buffers,_⟩ := env.pending src atWriter.input call.ready call.phase call.pending.current capturedReq
    obtain ⟨task,e,found,syscall,num,args,_⟩ := call.pending.entry
    have number : pipeNumber e=Spec.Llama2c.SYS_writev := congrArg BitVec.toNat (num.trans capturedReq.number)
    have registers : pipeArgs e=callArguments captured := args
    obtain ⟨enabled,each⟩ := PipeWrite.callback call.agrees call.alone call.pending call.ready call.phase
      capturedReq atWriter.input src scratch env atWriter.lowRet
    refine ⟨enabled,?_⟩
    intro answers z u step running
    rcases each answers with reject | ⟨raw,kernel,w,z',mid,ret,leg,post⟩
    · rw [reject] at step; contradiction
    cases ret.step.symm.trans step
    have same := running.thread_eq ret.running
    subst u
    obtain ⟨out,abi,store,count,back⟩ := PipeWrite.fwriteReturn frame scratch post leg
    obtain ⟨n,bound,path⟩ := back stack _ (pop out abi)
    have reached := post.reachable (quiet y.machine)
    apply (CallsInvariant.steps (fun loc => loc "__stdio_write" _ 12 _ WriteRequest.lookup rfl) path
      (b:=0) ?_).mono (by omega)
    apply CallReturn.afterExpiries
    intro k elapsed
    have history : TimersExpired mid.store k := store ▸ elapsed
    let result : CFG.Output Value KernelData Reg.count := {out with store := k}
    exact ⟨y.machine,answers,result,rfl,⟨abi,atWriter.vector,
      ⟨e,task,found,syscall,number,(congrArg (·.arg1) registers).trans capturedReq.descriptor,
        (congrArg (·.arg2) registers).trans capturedReq.iovec,(congrArg (·.arg3) registers).trans capturedReq.length⟩,
      ⟨sp,buffers⟩,⟨y,_,raw,kernel,w,mid,rfl,ret,post,count,history⟩,
      expiredReachableTimers (s:={y.machine with external := mid.store}) history reached⟩,rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
