import ProvableZdr.Llama2c.Musl.Stdio.WriteReply
import ProvableZdr.Llama2c.Musl.Stdio.WriteNormal

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
private theorem placed : image.entry "__stdio_write"=some ⟨Fn.__stdio_write.fn,place___stdio_write⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_write.fn,place___stdio_write⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="__stdio_write")) rfl

theorem syscallSite : SysCall image "__stdio_write" (Fn.__stdio_write.ir place___stdio_write) 11 12 :=
  ⟨lookup,⟨rfl,_,rfl,rfl⟩,0x40f0d3,Image.blockAddr_of_entry placed 11,Image.blockAddr_of_entry placed 12⟩

theorem resumeAddress : image.blockAddr "__stdio_write" 12=some 0x40f0d5 :=
  Image.blockAddr_of_entry placed 12

theorem Request.capture {c fd address n remain} {v w : Regs}
    (req : Request c fd address n remain v) (nr : callNumber w=callNumber v)
    (live : ∀ i (hi : i<Reg.count), Live (Fn.__stdio_write.live 11) i → w[i]=v[i]) :
    Request c fd address n remain w := by
  have same (i : Nat) (mem : i∈[2,3,4,5,6,7,12,13,14,15,39,53]) (bound : i<Reg.count) : w[i]=v[i] := by
    apply live
    have valid : ∀ i∈([2,3,4,5,6,7,12,13,14,15,39,53] : List Nat), Live (Fn.__stdio_write.live 11) i := by decide +kernel
    exact valid i mem
  have op (i : Nat) (mem : i∈[2,3,4,5,6,7,12,13,14,15,39,53]) (bound : i<Reg.count) := congrArg (Value.get 64) (same i mem bound)
  have ctl := savedControls_of_eq (op 53 (by decide) (by decide)) (congrArg
    (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) (same 39 (by decide) (by decide)))
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,ctl.trans req.controls⟩,nr.trans req.number,
    (op 7 (by decide) (by decide)).trans req.descriptor,(op 6 (by decide) (by decide)).trans req.iovec,
    (op 2 (by decide) (by decide)).trans req.length,?_⟩
  · exact (op 4 (by decide) (by decide)).trans req.sp
  · exact (op 3 (by decide) (by decide)).trans req.n32
  · exact (op 5 (by decide) (by decide)).trans req.n64
  · exact (op 12 (by decide) (by decide)).trans req.nr
  · exact (op 13 (by decide) (by decide)).trans req.iov
  · exact (op 14 (by decide) (by decide)).trans req.remaining
  · exact (op 15 (by decide) (by decide)).trans req.owner
  · change (Spec.Llama2c.fdIn (word w 7) [1,2] && decide ((word w 2).toNat≤2))=true
    rw [show word w 7=word v 7 from op 7 (by decide) (by decide),show word w 2=word v 2 from op 2 (by decide) (by decide)]
    exact req.allowed

/-- The VM captures the operands and registers that the actual prologue prepared. -/
theorem runRequest (G : Image.Instrs engineMachine image) {x : VM.State image} {tid c fd address n remain}
    {th : Thread KernelData} {v m s} (agree : Agrees G.lifting x) (running : Running x tid th)
    (sys : th.blockStep image=.kernel v m (.block "__stdio_write" 11 12 s))
    (req : Request c fd address n remain v) (inputs : StepInputs) :
    ∃ y w, (linuxUserVM image G.knows).step x (.run inputs)=.next y [] ∧ Agrees G.lifting y ∧
      PhaseChanged x.machine.external y.machine.external tid ∧ PendingCall y tid "__stdio_write" 11 12 s w ∧
      Request c fd address n remain w := by
  obtain ⟨y,step,ag,phase,w,pending,nr,live⟩ := agree.run_call G running (KernelStep.instruction syscallSite sys) syscallSite inputs
  exact ⟨y,w,step,ag,phase,pending,req.capture nr live⟩

/-- Every reply at the actual two-byte writev instruction either is rejected
or resumes the following machine block with the exact output effect and live registers. -/
theorem vmReply {K : Knows} {L : Lifting image K} {x : VM.State image} {tid c fd sp bs id}
    {v : Regs} {s : List (Frame KernelData)} (agree : Agrees L x) (pending : PendingCall x tid "__stdio_write" 11 12 s v)
    (req : Request c fd (iovAddr c) (iovCount c) (buffered c+count c) v) (quiet : CurrentQuiet x.machine.external)
    (h : Buffers c x.machine.external sp bs) (desc : TtyFd x.machine.external ((callArguments v).arg1.setWidth 32).toNat id)
    (kvm : x.machine.external.allKvmReferenced=true) (handler : ¬HandlerAt x.machine.external tid 0x40f0d5) (answers : List Answer) :
    (linuxUserVM image K).step x (.reply answers)=.reject ∨ ∃ raw out w z, Effect x.machine.external id bs raw out ∧
      ReturnedRegs v raw w ∧ Loop c (iovAddr c) (iovCount c) (buffered c+count c) w ∧
      CallReturns L x answers tid "__stdio_write" 12 s (Fn.__stdio_write.b12 place___stdio_write) out w z := by
  rcases pending.reply_memory_every agree (Effect x.machine.external id bs) quiet req.number
      (fun ans => everyReply h _ desc req.iovec req.length kvm ans profileCpu)
      (fun _ _ e => ⟨e.frame.1,e.frame.2.1,e.frame.2.2.1,CodeKept.of_backing e.frame.2.2.2.2.1⟩)
      (fun _ _ e => e.frame.2.2.2.1) (fun _ _ e => h.noRestart e) lookup (by rfl) resumeAddress handler answers with reject|⟨raw,out,e,w,z,registers,resumed⟩
  · exact .inl reject
  · have keep := KernelStep.returned_keeps registers
    have callee : CalleeSavedKept v w := ⟨congrArg (Value.get 64) keep.1,congrArg (Value.get 64) keep.2.2.1,
      congrArg (Value.get 64) keep.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.2.1,
      congrArg (Value.get 64) keep.2.2.2.2.2.2.1,keep.2.2.2.2.2.2.2⟩
    exact .inr ⟨raw,out,w,z,e,registers,req.toLoop.kept callee (congrArg (Value.get 64) keep.2.1),resumed⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
