import ProvableZdr.Llama2c.RunState.Machine.MessagePrefix
import ProvableZdr.Llama2c.RunState.Machine.MessageExit
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Timers

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img WriteRequest

/-- The reply observed by the caller is the one that executed its fifteen-byte
    writev. The actual returned store also records expiries during both epilogues. -/
structure MessageReturned {K : Knows} (L : Lifting image K) (c writer : Call) (tid : Tid)
    (id : PipeId) (stack : Frames) (before : KernelState) (answers : List Syscalls.Answer) (out : Out) : Prop where
  abi : c.Returns out
  vector : entries writer = [⟨0x413000,15⟩]
  reply : ∃ (y z : LinuxUserProofs.VM.State image), ∃ raw kernel w mid, y.machine = before ∧
    CallReturns L y answers tid "__stdio_write" 12 (Fwrite.frames (Diagnostic.frames 23 0x4017af stack))
      (Fn.__stdio_write.b12 place___stdio_write) kernel w z ∧
    PipeWrite.Post writer 2 id tid before raw kernel z.machine.external w mid ∧
    word out.values 0 = Fwrite.resultItems c (word mid.values 0) ∧
    TimersExpired mid.store out.store
  timers : ReachableTimersQuiet {before with external := out.store} tid

private theorem popMessage {c : Call} (pc : c.ret=0x4017af) {o : Out} (abi : c.Returns o) (stack : Frames) :
    Thread.ret image (Diagnostic.frames 23 0x4017af stack) o =
      .next (ProvableZdr.Llama2c.RunState.block 23 (Fn.malloc_run_state.b23 π) o.values o.store stack) := by
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  rw [Diagnostic.frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),
    Thread.enter_of_func ProvableZdr.Llama2c.RunState.lookup]
  rfl

/-- Run the installed stderr callback at the physical writev site. Selecting a
    reply produces exactly one observation and returns to malloc_run_state b23. -/
theorem messageReplySegment {K : Knows} {L : Lifting image K} {tid : Tid} {id : PipeId}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {c core writer : Call} {sp v regs} (stack : Frames)
    (atWriter : MessageWriterAt c core writer) (pc : c.ret=0x4017af)
    (frame : PipeWrite.FwriteFrame c core writer) (src : Source writer sp) (scratch : Scratch writer)
    (env : PipeWrite.Environment writer 2 id)
    (quiet : ∀ s : KernelState, ReachableTimersQuiet {s with external := writer.mem} tid)
    (sys : (WriteRequest.block 11 Fn.__stdio_write.b11 v (prepared writer)
        (Fwrite.frames (Diagnostic.frames 23 0x4017af stack))).blockStep image =
      .kernel regs (prepared writer) (.block "__stdio_write" 11 12
        (Fwrite.frames (Diagnostic.frames 23 0x4017af stack))))
    (req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer + count writer) regs) :
    CallsSegment L tid obs (fun log t => ∃ before answers out,
      log = acc ++ obs before (.reply answers) ∧ MessageReturned L c writer tid id stack before answers out ∧
      t = ProvableZdr.Llama2c.RunState.block 23 (Fn.malloc_run_state.b23 π) out.values out.store stack)
      (57+2) acc (WriteRequest.block 11 Fn.__stdio_write.b11 v (prepared writer)
        (Fwrite.frames (Diagnostic.frames 23 0x4017af stack))) := by
  let frames := Diagnostic.frames 23 0x4017af stack
  apply CallsInvariant.inlineSyscall WriteRequest.syscallSite (·=regs)
  · intro k _
    refine ⟨regs,rfl,KernelStep.instruction WriteRequest.syscallSite ?_⟩
    change (WriteRequest.block 11 Fn.__stdio_write.b11 v k (Fwrite.frames frames)).blockStep image = _
    rw [Thread.blockStep_enter WriteRequest.lookup] at sys ⊢
    change Thread.Outcome.kernel _ _ _ = Thread.Outcome.kernel _ _ _ at sys
    rw [←(Thread.Outcome.kernel.inj sys).1]
    rfl
  · intro raw same y captured k call
    subst raw
    obtain ⟨enabled,each⟩ := PipeWrite.callback call.agrees call.alone call.pending call.ready call.phase
      (req.capture call.number call.live) atWriter.input src scratch env atWriter.lowRet
    refine ⟨enabled,?_⟩
    intro answers z u step running
    rcases each answers with reject | ⟨raw,kernel,w,z',mid,ret,leg,post⟩
    · rw [reject] at step; contradiction
    cases ret.step.symm.trans step
    have same := running.thread_eq ret.running
    subst u
    obtain ⟨out,abi,store,count,back⟩ := PipeWrite.fwriteReturn frame scratch post leg
    obtain ⟨n,bound,path⟩ := back frames _ (popMessage pc abi stack)
    have reached := post.reachable (quiet y.machine)
    apply (CallsInvariant.steps (fun loc => loc "__stdio_write" _ 12 _ WriteRequest.lookup rfl) path
      (b:=0) ?_).mono (by omega)
    apply CallReturn.afterExpiries
    intro k elapsed
    have history : TimersExpired mid.store k := store ▸ elapsed
    let result : Out := {out with store := k}
    exact ⟨y.machine,answers,result,rfl,⟨abi,atWriter.vector,⟨y,_,raw,kernel,w,mid,rfl,ret,post,count,history⟩,
      expiredReachableTimers (s:={y.machine with external := mid.store}) history reached⟩,rfl⟩

end ProvableZdr.Llama2c.RunState.Machine
