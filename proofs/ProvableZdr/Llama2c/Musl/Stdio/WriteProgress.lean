import ProvableZdr.Llama2c.Musl.Stdio.WriteVM
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

/-- The blocking tty can accept the whole vector. The witness supplies exactly
one successful user-copy answer per vector entry, including a zero-length one. -/
theorem cleanDispatch {c k sp bs id} (h : Buffers c k sp bs) (a : RawArguments)
    (fd : TtyFd k (a.arg1.setWidth 32).toNat id) (vec : a.arg2=iovAddr c) (cnt : a.arg3=iovCount c)
    {w} (perm : fd.descriptor.openFile.writable?=some w) (kvm : k.allKvmReferenced=true) :
    ∃ out, Effect k id bs (BitVec.ofNat 64 bs.length) out ∧
      Syscalls.execute k 20 a (List.replicate (entries c).length .ok) profileCpu =
        .ok ⟨.returns (BitVec.ofNat 64 bs.length),out,[]⟩ := by
  let ans := List.replicate (entries c).length Answer.ok
  let body := Writev.execute (Writev.Arguments.decode a)
  let out := if bs=[] then k else emitted k id bs
  have effect : Effect k id bs (BitVec.ofNat 64 bs.length) out := by
    by_cases he : bs=[]
    · subst bs; exact .empty rfl
    · simpa only [out,ite_eq_right he] using Effect.output (k:=k) (id:=id) (bs:=bs)
  have present : k.currentTask?.isSome=true := by
    cases ht : k.currentTask? with
    | some => rfl
    | none => have sel := h.selected; simp [KernelData.currentSpace?,ht] at sel
  have ran := clean (growths:=some []) (cpu:=profileCpu) h a fd vec cnt perm
  have grown := growingStacks_run_ok body ⟨k,ans,[],none,profileCpu⟩ _ _ ran
  refine ⟨out,effect,runOutcome_release_returns k out ans (growingStacks body) _
    (growths:=none) (cpu':=profileCpu) ?_ (effect.frame.2.2.2.2.2.1.trans kvm) ?_⟩
  · exact grown
  · rw [effect.frame.2.2.2.2.2.2]; exact present

/-- A live writable tty supplies at least one accepting decision. Every other
decision is covered by the same dispatch semantics and resumes a lone task or rejects. -/
theorem progress {K : Knows} {L : Lifting image K} {x : VM.State image} {tid c fd sp bs id v s}
    (agree : Agrees L x) (pending : PendingCall x tid "__stdio_write" 11 12 s v) (alone : OnlyTask x.machine tid)
    (req : Request c fd (iovAddr c) (iovCount c) (buffered c+count c) v) (quiet : CurrentQuiet x.machine.external)
    (h : Buffers c x.machine.external sp bs) (desc : TtyFd x.machine.external ((callArguments v).arg1.setWidth 32).toNat id)
    {w} (perm : desc.descriptor.openFile.writable?=some w)
    (kvm : x.machine.external.allKvmReferenced=true) (handler : ¬HandlerAt x.machine.external tid 0x40f0d5) :
    ReplyEvery K tid x := by
  obtain ⟨out,effect,ran⟩ := cleanDispatch h _ desc req.iovec req.length perm kvm
  exact replyEvery_of_memory agree pending alone (Effect x.machine.external id bs) quiet req.number
    (fun ans => everyReply h _ desc req.iovec req.length kvm ans profileCpu)
    (fun _ _ e => ⟨e.frame.1,e.frame.2.1,e.frame.2.2.1,CodeKept.of_backing e.frame.2.2.2.2.1⟩)
    (fun _ _ e => e.frame.2.2.2.1) (fun _ _ e => h.noRestart e) (fun _ _ e => by cases e <;> exact Nat.le_refl _)
    ⟨_,_,out,effect,ran⟩ lookup (by rfl) resumeAddress handler

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
