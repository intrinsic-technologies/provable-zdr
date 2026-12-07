import ProvableZdr.Llama2c.Musl.Stdio.WinsizeKernel
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

structure Operands (c : Call) (v : Regs) : Prop extends Saved c v where
  number : callNumber v=16
  fd : (callArguments v).arg1=1
  command : (callArguments v).arg2=0x5413
  pointer : (callArguments v).arg3=c.rsp-16

theorem Saved.ofRegisters {c : Call} {v w : Regs} (h : Saved c v)
    (same : ∀ i∈([3,4,5,8,9,10,12,13,14,15,39,53] : List Nat), ∀ h : i<Reg.count, w[i]=v[i]) :
    Saved c w := by
  have op (i : Nat) (hi : i∈([3,4,5,8,9,10,12,13,14,15,39,53] : List Nat)) (bound : i<Reg.count) :=
    congrArg (Value.get 64) (same i hi bound)
  refine ⟨(op 8 (by decide) (by decide)).trans h.file,(op 9 (by decide) (by decide)).trans h.source,
    (op 10 (by decide) (by decide)).trans h.count,(op 4 (by decide) (by decide)).trans h.stack,h.abi.trans ?_⟩
  exact ⟨op 3 (by decide) (by decide),op 5 (by decide) (by decide),op 12 (by decide) (by decide),
    op 13 (by decide) (by decide),op 14 (by decide) (by decide),op 15 (by decide) (by decide),
    savedControls_of_eq (op 53 (by decide) (by decide)) (congrArg
      (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) (same 39 (by decide) (by decide)))⟩

theorem Operands.capture {c v w} (h : Operands c v) (num : callNumber w=callNumber v)
    (live : ∀ i (hi : i<Reg.count), Live (Fn.__stdout_write.live 2) i → w[i]=v[i]) : Operands c w := by
  have valid : ∀ i∈([3,4,5,8,9,10,12,13,14,15,39,53] : List Nat), Live (Fn.__stdout_write.live 2) i := by decide +kernel
  exact ⟨h.toSaved.ofRegisters (fun i mem hi => live i hi (valid i mem)),num.trans h.number,
    (congrArg (Value.get 64) (live 7 (by decide) (by decide))).trans h.fd,
    (congrArg (Value.get 64) (live 6 (by decide) (by decide))).trans h.command,
    (congrArg (Value.get 64) (live 2 (by decide) (by decide))).trans h.pointer⟩

theorem resumeAddress : image.blockAddr "__stdout_write" 3=some 0x40f13c := Image.blockAddr_of_entry placed 3

/-- Every possible VM reply at the release ioctl instruction, including a
short copy followed by EFAULT. R8, R9 and R10 still hold the writer arguments. -/
theorem repliesDirection {K : Knows} {L : Lifting image K} {x : VM.State image} {tid c sp id s v}
    (agree : Agrees L x) (pending : PendingCall x tid "__stdout_write" 2 3 s v) (args : Operands c v)
    (h : Winsize.Buffer x.machine.external sp (c.rsp-16)) (d : WriteRequest.TtyFd x.machine.external 1 id)
    (ordinary : d.descriptor.openFile.hasFlag OpenFlags.O_PATH=false) (quiet : CurrentQuiet x.machine.external)
    (kvm : x.machine.external.allKvmReferenced=true) (handler : ¬HandlerAt x.machine.external tid 0x40f13c)
    (alone : OnlyTask x.machine tid) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers)=.reject ∨
      ∃ raw out w z, Winsize.Effect x.machine.external sp (c.rsp-16) raw out ∧ word w 0=raw ∧ Saved c w ∧ w[22]=v[22] ∧
        CallReturns L x answers tid "__stdout_write" 3 s (Fn.__stdout_write.b3 place___stdout_write) out w z := by
  have fd : ((callArguments v).arg1.setWidth 32).toNat=1 := by rw [args.fd]; rfl
  let target : WriteRequest.TtyFd x.machine.external ((callArguments v).arg1.setWidth 32).toNat id :=
    { d with number := d.number.trans fd.symm }
  have path : target.descriptor.openFile.hasFlag OpenFlags.O_PATH=false := ordinary
  have every := Winsize.everyReply h _ target path args.command args.pointer kvm
  have accept := Winsize.hangupReply h _ target path args.command args.pointer kvm profileCpu
  have keep := fun raw out (e : Winsize.Effect x.machine.external sp (c.rsp-16) raw out) => e.memory h
  have proc (raw out) (e : Winsize.Effect x.machine.external sp (c.rsp-16) raw out) :
      out.processes=x.machine.external.processes := by cases e <;> rfl
  have restart (raw out) (e : Winsize.Effect x.machine.external sp (c.rsp-16) raw out) :
      Errno.restartCode? raw = none := by
    cases e with
    | hungUp => decide
    | reported => split <;> decide
  refine ⟨replyEvery_of_memory agree pending alone _ quiet args.number (fun ans => every ans profileCpu) keep proc restart
    (fun _ _ e => by cases e <;> exact Nat.le_refl _) ⟨_,_,_,.hungUp,accept⟩ lookup (by rfl) resumeAddress handler,?_⟩
  intro answers
  rcases pending.reply_memory_every agree _ quiet args.number (fun ans => every ans profileCpu) keep proc restart lookup
    (by rfl) resumeAddress handler answers with no|⟨raw,out,e,w,z,regs,done_⟩
  · exact .inl no
  · have safe : ∀ i∈([3,4,5,8,9,10,12,13,14,15,39,53] : List Nat), i≠0 ∧ i≠1 ∧ i≠11 := by decide
    exact .inr ⟨_,_,_,_,e,congrArg (Value.get 64) regs.1,args.toSaved.ofRegisters
      (fun i mem hi => regs.2 i hi (safe i mem).1 (safe i mem).2.1 (safe i mem).2.2),regs.2 22 (by decide) (by decide) (by decide) (by decide),done_⟩

theorem replies {K : Knows} {L : Lifting image K} {x : VM.State image} {tid c sp id s v}
    (agree : Agrees L x) (pending : PendingCall x tid "__stdout_write" 2 3 s v) (args : Operands c v)
    (h : Winsize.Buffer x.machine.external sp (c.rsp-16)) (d : WriteRequest.TtyFd x.machine.external 1 id)
    (ordinary : d.descriptor.openFile.hasFlag OpenFlags.O_PATH=false) (quiet : CurrentQuiet x.machine.external)
    (kvm : x.machine.external.allKvmReferenced=true) (handler : ¬HandlerAt x.machine.external tid 0x40f13c)
    (alone : OnlyTask x.machine tid) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers)=.reject ∨
      ∃ raw out w z, Winsize.Effect x.machine.external sp (c.rsp-16) raw out ∧ word w 0=raw ∧ Saved c w ∧
        CallReturns L x answers tid "__stdout_write" 3 s (Fn.__stdout_write.b3 place___stdout_write) out w z := by
  obtain ⟨progress,all⟩ := repliesDirection agree pending args h d ordinary quiet kvm handler alone
  refine ⟨progress,?_⟩; intro answers
  rcases all answers with no|⟨raw,out,w,z,e,rax,saved,_,back⟩
  · exact .inl no
  · exact .inr ⟨raw,out,w,z,e,rax,saved,back⟩

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite

