import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Kernel
import ProvableZdr.Llama2c.Musl.Stdio.WriteVM

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Resume the current caller using one successful execution on the specified
    answer packet. The kernel store and RAX are fixed by this equation. -/
theorem acceptedWrite {K : Knows} {L : Lifting Img.image K} {x : LinuxUserProofs.VM.State Img.image}
    {tid stack regs answers raw kernel id} {bytes : List UInt8}
    (ag : Agrees L x) (pending : PendingCall x tid "__stdio_write" 11 12 stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (handler : ¬ HandlerAt x.machine.external tid 0x40f0d5) (size : bytes.length ≤ Syscalls.Files.maxRwCount)
    (effect : Effect x.machine.external id bytes raw kernel)
    (execution : Syscalls.execute x.machine.external (callNumber regs) (callArguments regs) answers profileCpu =
      .ok ⟨.returns raw,kernel,[]⟩) :
    ∃ w y, ReturnedRegs regs raw w ∧ CallReturns L x answers tid "__stdio_write" 12 stack
      (Img.Fn.__stdio_write.b12 Img.place___stdio_write) kernel w y := by
  obtain ⟨task,e,found,phase,nr,args,cont⟩ := pending.entry
  have caller := quiet.task pending.current found
  have memory := effect.memory
  have addr := (cont raw).1
  have rip : (e.complete raw).RIP=0x40f0d5 := Option.some.inj (addr.symm.trans WriteRequest.resumeAddress)
  have heffect : ReturnsToCaller Img.image x.machine.external kernel tid raw (e.complete raw).RIP :=
    ReturnsToCaller.of_memory (memory.1.trans pending.current)
      (fun t h => by rw [found] at h; cases h; exact ⟨phase,caller.signals⟩)
      memory.2.1 memory.2.2.1 (CodeKept.of_backing memory.2.2.2.2.1) memory.2.2.2.1 rfl (cont raw).2.1
      (rip ▸ handler) (effect.restart size) (fun t h => by rw [found] at h; cases h; exact caller.notify)
      (caller.noRseq.of_tasks memory.2.1).areasKept
  obtain ⟨t,e',ht,ph,reply⟩ := ag.reply_syscall pending.current pending.position found phase caller.filters
    (nr ▸ args ▸ execution) rfl heffect addr WriteRequest.lookup (by rfl)
  have same : kernel.task? tid=x.machine.external.task? tid := by unfold KernelData.task?; rw [memory.2.1]
  obtain rfl : t=task := Option.some.inj (ht.symm.trans (same.trans found))
  obtain rfl : e'=e := (Task.Phase.syscall.inj (ph.symm.trans phase))
  obtain ⟨y,ret⟩ := ReplyReturns.callReturns (img:=Img.image) (L:=L) (value:=raw) (k':=kernel) (body:=Img.Fn.__stdio_write.b12 Img.place___stdio_write) reply (memory.1.trans pending.current) ht phase
  exact ⟨_,y,(cont raw).2.2,ret⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
