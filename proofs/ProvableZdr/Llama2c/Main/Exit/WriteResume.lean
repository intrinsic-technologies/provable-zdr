import ProvableZdr.Llama2c.Main.Exit.WriteAfter
import ProvableZdr.Llama2c.Musl.Stdio.KernelStep

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Musl.Stdio Musl.Stdio.WriteRequest Img

/-- Reflect a recorded pipe flush back to block 12 of the actual writer. Its
return registers and loop operands belong to the same accepted engine step. -/
theorem resumeFlush {l : Launch} {x : State image} {t e as n rs regs c fd}
    (ag : Agrees instrs.lifting x) (pending : PendingCall x l.tid "__stdio_write" 11 12 rs regs)
    (pipe : PendingPipe l x.machine e) (req : Request c fd (iovAddr c) (iovCount c) (buffered c+count c) regs)
    (go : Engine.step P x.machine (.reply as) = .next t [])
    (result : FlushReturned l x.machine t e as n) (handler : ¬HandlerAt x.machine.external l.tid 0x40f0d5) :
    ∃ k w z, CallReturns instrs.lifting x as l.tid "__stdio_write" 12 rs (Fn.__stdio_write.b12 place___stdio_write) k w z ∧
      z.machine = t ∧ word w 0 = reg t .rax ∧ Loop c (iovAddr c) (iovCount c) (buffered c+count c) w := by
  obtain ⟨v,k,task,found,_,store,rfl,_⟩ := result
  obtain ⟨_,⟨old,selected,phase⟩,_⟩ := pipe
  have sameOld := Option.some.inj (selected.symm.trans found)
  subst old
  obtain ⟨saved,e',selected',phase',_,_,returns⟩ := pending.entry
  have sameSaved := Option.some.inj (selected'.symm.trans found)
  subst saved
  have sameCall := Task.Phase.syscall.inj (phase'.symm.trans phase)
  subst e'
  obtain ⟨addr,ready,regs'⟩ := returns v
  have rip := Option.some.inj (addr.symm.trans WriteRequest.resumeAddress)
  have oldHandler : ¬HandlerAt x.machine.external l.tid (e.complete v).RIP := rip ▸ handler
  have tasks : k.tasks=x.machine.external.tasks := by rcases store with rfl | ⟨q,rfl⟩ <;> rfl
  have cur : k.current=some l.tid := by rcases store with rfl | ⟨q,rfl⟩ <;> exact pending.current
  have same : k.task? l.tid=some task := by simpa only [KernelData.task?,tasks] using found
  have ch : PhaseChanged k (k.setTask l.tid {task with phase:=.user}) l.tid :=
    ⟨task,.user,same,by simp [Task.heldWait,phase],rfl,rfl⟩
  have reply : ReplyReturns instrs.lifting x as l.tid "__stdio_write" 12 rs (Fn.__stdio_write.b12 place___stdio_write)
      task e v k := by
    refine ag.reply_returns (task':={task with phase:=.user}) pending.current pending.position found go cur (by simp [task?_setTask])
      rfl rfl ?_ ?_ addr ready WriteRequest.lookup rfl oldHandler ?_
    · intro tid other; rw [task?_setTask,if_neg (Ne.symm other)]; change k.tasks[tid]?=_; rw [tasks]; rfl
    · intro sid h; rcases store with rfl | ⟨q,rfl⟩ <;> exact h
    · intro h
      have before := ch.handlerAt.mp h
      rcases store with rfl | ⟨q,rfl⟩ <;> exact oldHandler before
  obtain ⟨z,ret⟩ := reply.callReturns cur same phase
  have eq := (step_next ret.step).1.symm.trans go
  have mach := (LinuxUser.Step.Result.next.inj eq).1
  have keep := KernelStep.returned_keeps regs'
  have callee : CalleeSavedKept regs (argsOf (e.complete v)) :=
    ⟨congrArg (Value.get 64) keep.1,congrArg (Value.get 64) keep.2.2.1,
      congrArg (Value.get 64) keep.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.1,
      congrArg (Value.get 64) keep.2.2.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.2.2.1,keep.2.2.2.2.2.2.2⟩
  have ax : reg (returned x.machine e v (k.setTask l.tid {task with phase := .user})) .rax = v := by
    change (Vector.set e.context.GPR (0 : Nat) v (by decide))[0]'(by decide : 0 < 32) = v
    simp
  exact ⟨k,_,z,ret,mach,(congrArg (Value.get 64) regs'.1).trans ax.symm,
    req.toLoop.kept callee (congrArg (Value.get 64) keep.2.1)⟩

end ProvableZdr.Llama2c.Main.Exit
