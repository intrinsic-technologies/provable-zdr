import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Accepted
import ProvableZdr.Llama2c.Musl.Stdio.WriteVM

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img
open WriteRequest

/-- The raw kernel output is still the store whose pipe and epoll update
    precedes the return to user mode. All subsequent FILE and errno stores
    are described by the linked callback's return contract. -/
structure Post (c : Call) (fd : BitVec 32) (id : PipeId) (tid : Tid) (before : KernelState)
    (raw : BitVec 64) (kernel resumed : KernelData) (v : Regs) (o : Output Value KernelData Reg.count) : Prop where
  current : before.external.current = some tid
  entered : ∃ prior, TimersExpired (prepared c) prior ∧ PhaseChanged prior before.external tid
  made : MadeCall before 20 (fun a => a.arg1 = fd.signExtend 64 ∧ a.arg2 = iovAddr c ∧
    a.arg3 = iovCount c ∧ Spec.Llama2c.ttyArgsOk 20 a = true)
  effect : Effect before.external id (outputBytes c) raw kernel
  phase : PhaseChanged kernel resumed tid
  rax : word v 0 = raw
  loop : Loop c (iovAddr c) (iovCount c) (buffered c+count c) v
  returned : WriteRequest.Returned c v resumed o

/-- The native pending writev is productive. Every accepted answer resumes at
    0x40f0d5 and executes the callback epilogue in at most 39 instructions. -/
theorem callbackAnswered {K : Knows} {L : Lifting image K} {x : LinuxUserProofs.VM.State image}
    {tid c fd id sp v stack prior} (ag : Agrees L x) (only : OnlyTask x.machine tid)
    (pend : PendingCall x tid "__stdio_write" 11 12 stack v)
    (times : TimersExpired (prepared c) prior) (phase : PhaseChanged prior x.machine.external tid)
    (req : Request c fd (iovAddr c) (iovCount c) (buffered c+count c) v)
    (input : Input c fd) (src : Source c sp) (scratch : Scratch c) (env : Environment c fd id)
    (retLow : c.ret.toNat < Memory.userLimit) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers) = .reject ∨
      ∃ raw kernel w y o, CallReturns L x answers tid "__stdio_write" 12 stack
        (Fn.__stdio_write.b12 place___stdio_write) kernel w y ∧
        ReturnedRegs v raw w ∧
        Syscalls.execute x.machine.external 20 (callArguments v) answers profileCpu = .ok ⟨.returns raw,kernel,[]⟩ ∧
        ExecWithin image 39 (block 12 Fn.__stdio_write.b12 w y.machine.external []) o ∧
        Post c fd id tid x.machine raw kernel y.machine.external w o := by
  obtain ⟨buf,target,quiet,handler,kvm⟩ := env.pending src input times phase pend.current req
  obtain ⟨each,enabled⟩ := replies buf _ target req.iovec req.length env.short kvm profileCpu
  let R := Effect x.machine.external id (outputBytes c)
  have kernelMemory (raw dst) (h : R raw dst) :
      dst.current = x.machine.external.current ∧ dst.tasks = x.machine.external.tasks ∧
      dst.spaces = x.machine.external.spaces ∧ CodeKept x.machine.external dst code :=
    ⟨h.memory.1,h.memory.2.1,h.memory.2.2.1,CodeKept.of_backing h.memory.2.2.2.2.1⟩
  have size := contentsLength buf.contents
  have bounded : (outputBytes c).length ≤ maxRwCount := size ▸ buf.small
  refine ⟨replyEvery_of_memory ag pend only R quiet req.number each kernelMemory
    (fun _ _ e => e.memory.2.2.2.1) (fun _ _ e => e.restart bounded)
    (fun _ _ e => Nat.le_of_eq e.timers) enabled lookup (by rfl) resumeAddress handler, ?_⟩
  intro answers
  rcases each answers with ⟨err,rejected⟩ | ⟨raw,kernel,effect,execution⟩
  · exact .inl (pend.reply_input quiet (req.number ▸ rejected))
  obtain ⟨w,y,registers,resume⟩ := acceptedWrite ag pend quiet handler bounded effect (req.number ▸ execution)
  have keep := KernelStep.returned_keeps registers
  have callee : CalleeSavedKept v w := ⟨congrArg (Value.get 64) keep.1,congrArg (Value.get 64) keep.2.2.1,
    congrArg (Value.get 64) keep.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.1,
    congrArg (Value.get 64) keep.2.2.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.2.2.1,keep.2.2.2.2.2.2.2⟩
  have live := req.toLoop.kept callee (congrArg (Value.get 64) keep.2.1)
  have rv : word w 0 = raw := congrArg (Value.get 64) registers.1
  have before := phase.memory (phase.current.symm.trans pend.current)
  have fresh := resume.store.memory (effect.memory.1.trans pend.current)
  have hs := fresh.1.trans (effect.memory.2.2.2.2.2.2.trans (before.1.trans times.memory.1))
  have hb := fresh.2.trans (effect.memory.2.2.2.2.1.trans (before.2.trans times.memory.2.1))
  obtain ⟨room,apart⟩ := scratch.resume input live.sp (congrArg Prod.fst live.controls) hs hb
  obtain ⟨o,path,returned⟩ := after live (rv ▸ effect.classify size) buf.small room
    (ResumeFrame.ofPrepared input retLow hs hb) apart
  obtain ⟨t,ref,found,nr,args⟩ := pend.madeCall
  refine .inr ⟨raw,kernel,w,y,o,resume,registers,execution,path,⟨pend.current,⟨prior,times,phase⟩,
    ⟨t,ref,found,nr.trans req.number,args ▸ ⟨req.descriptor,req.iovec,req.length,req.allowed⟩⟩,
    effect,resume.store,rv,live,returned⟩⟩

theorem callback {K : Knows} {L : Lifting image K} {x : LinuxUserProofs.VM.State image}
    {tid c fd id sp v stack prior} (ag : Agrees L x) (only : OnlyTask x.machine tid)
    (pend : PendingCall x tid "__stdio_write" 11 12 stack v)
    (times : TimersExpired (prepared c) prior) (phase : PhaseChanged prior x.machine.external tid)
    (req : Request c fd (iovAddr c) (iovCount c) (buffered c+count c) v)
    (input : Input c fd) (src : Source c sp) (scratch : Scratch c) (env : Environment c fd id)
    (retLow : c.ret.toNat < Memory.userLimit) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers) = .reject ∨
      ∃ raw kernel w y o, CallReturns L x answers tid "__stdio_write" 12 stack
        (Fn.__stdio_write.b12 place___stdio_write) kernel w y ∧
        ExecWithin image 39 (block 12 Fn.__stdio_write.b12 w y.machine.external []) o ∧
        Post c fd id tid x.machine raw kernel y.machine.external w o := by
  obtain ⟨progress,every⟩ := callbackAnswered ag only pend times phase req input src scratch env retLow
  refine ⟨progress,fun answers => ?_⟩
  rcases every answers with rejected | ⟨raw,k,w,y,o,ret,_,_,run,post⟩
  · exact .inl rejected
  · exact .inr ⟨raw,k,w,y,o,ret,run,post⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
