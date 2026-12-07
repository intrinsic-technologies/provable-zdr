import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Callback
import ProvableZdr.Llama2c.Musl.Stdio.WriteCall
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img WriteRequest

structure Writer where
  caller : Call
  fd : BitVec 32
  sink : PipeId
  space : AddressSpace
  tid : Tid

structure WriterEntry (a : Writer) : Prop where
  input : Input a.caller a.fd
  source : Source a.caller a.space
  scratch : Scratch a.caller
  pipe : Environment a.caller a.fd a.sink
  ret : a.caller.ret.toNat < Memory.userLimit
  current : a.caller.mem.current=some a.tid

/-- The answer packet recorded in the transcript executed on the captured
    registers, producing this precise raw return and kernel store. -/
def WriteAnswer (before : KernelState) (answers : List Syscalls.Answer) (raw : BitVec 64) (kernel : KernelData) : Prop :=
  ∃ args, MadeCall before 20 (· = args) ∧ Spec.Llama2c.ttyArgsOk 20 args=true ∧
    Syscalls.execute before.external 20 args answers profileCpu = .ok ⟨.returns raw,kernel,[]⟩

/-- The native FILE callback's physical reply and RET, including expiries while
    restoring FILE fields, errno and callee saves. -/
def pipeWriteSpec : CallsSpec true where
  Ctx := Writer
  pre a v m := a.caller.Holds v m ∧ WriterEntry a
  post a o rs := ∃ x answers raw kernel resumed v mid,
    rs=[(x,.reply answers)] ∧ Post a.caller a.fd a.sink a.tid x raw kernel resumed v mid ∧
    WriteAnswer x answers raw kernel ∧ o={mid with store:=o.store} ∧ TimersExpired mid.store o.store ∧ o.values[22]=a.caller.args[22]

theorem pipeWriteBudget (limit : Nat) : CallsBudgetAt image "__stdio_write" pipeWriteSpec limit 71 := by
  rintro a _ _ _ ⟨⟨rfl,rfl⟩,ready⟩ stack
  obtain ⟨t,w,args,entry,⟨n,bound,path⟩,sys,req,entryFlag⟩ := requestDirection a.caller ready.input stack
  refine ⟨t,entry,?_⟩
  intro K L tid current only α obs acc
  have owner := Option.some.inj (current.symm.trans ready.current)
  subst tid
  have atSys : CallsSegment L a.tid obs (CallsEnd (K:=K) image pipeWriteSpec a stack a.tid obs acc) (39+2) acc
      (block 11 Fn.__stdio_write.b11 w (prepared a.caller) stack) := by
    apply CallsInvariant.inlineSyscall syscallSite (·=args)
    · intro k _
      refine ⟨args,rfl,KernelStep.instruction syscallSite ?_⟩
      change (block 11 Fn.__stdio_write.b11 w k stack).blockStep image=_
      rw [Thread.blockStep_enter WriteRequest.lookup,Fn.__stdio_write.b11_eval,Thread.transfer_call_sys] at sys ⊢
      cases sys; rfl
    · intro raw eq y regs k call
      subst raw
      obtain ⟨enabled,all⟩ := callbackAnswered call.agrees call.alone call.pending call.ready call.phase
        (req.capture call.number call.live) ready.input ready.source ready.scratch ready.pipe ready.ret
      refine ⟨enabled,?_⟩
      intro answers z u step running
      rcases all answers with reject | ⟨raw,kernel,v,z',mid,resume,returned,dispatch,execution,post⟩
      · rw [reject] at step; contradiction
      · cases resume.step.symm.trans step
        cases running.thread_eq resume.running
        obtain ⟨task,ref,found,nr,argsAt⟩ := call.pending.madeCall
        have request := req.capture call.number call.live
        have answered : WriteAnswer y.machine answers raw kernel :=
          ⟨callArguments regs,⟨task,ref,found,nr.trans request.number,argsAt ▸ rfl⟩,request.allowed,dispatch⟩
        have enterTail : Thread.enter image "__stdio_write" 12 v z.machine.external []=some (block 12 Fn.__stdio_write.b12 v z.machine.external []) := by
          rw [Thread.enter_of_func WriteRequest.lookup]; rfl
        have flag := (Direction.within (by decide) enterTail execution).trans
          ((returned.2 22 (by decide) (by decide) (by decide) (by decide)).trans
            ((call.live 22 (by decide) (by decide +kernel)).trans entryFlag))
        apply CallReturn.segmentReturning execution rfl stack (fun loc => loc "__stdio_write" _ 12 _ WriteRequest.lookup rfl)
        intro final m elapsed atRet
        exact CallsEnd.of_returnThread (rs:=[(y.machine,.reply answers)]) atRet
          ⟨y.machine,answers,raw,kernel,_,v,mid,rfl,post,answered,rfl,elapsed,flag⟩ (by simp [callsObserved])
  exact (CallsInvariant.steps (fun loc => loc.enterFn entry) path atSys).mono (by omega)

theorem pipeWriteContract : SatisfiesCalls image "__stdio_write" pipeWriteSpec :=
  fun limit => ⟨71,pipeWriteBudget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
