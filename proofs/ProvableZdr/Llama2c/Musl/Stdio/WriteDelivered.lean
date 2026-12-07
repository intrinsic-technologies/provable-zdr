import ProvableZdr.Llama2c.Musl.Stdio.WriteInvTarget

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

/-- A writer that leaves a nonzero write cursor delivered both vectors to
the actual tty, including the zero-length case. -/
theorem Post.delivered {a o rs tty} (post : Post a o rs) (r : Ready a)
    (found : a.caller.mem.tty? a.tty=some tty) (success : field o.store (file a.caller) 40 64≠0) :
    o.store.tty? a.tty=some {tty with output:=tty.output++outputBytes a.caller} := by
  have view := (post.boundary r).2.1
  obtain ⟨before,_,tid,raw,k,resumed,v,_,cur,phase,_,effect,restore,ax,_,back⟩ := post
  obtain ⟨m,kept,_,_,store⟩ := back.store
  have access := fileAccessOfSpace r.input.access (kept.space.trans (back.frame.space.symm.trans view))
  have good : ¬Musl.ErrorResult raw := by
    intro err; apply success; rw [store,ax,ite_eq_left err]; exact (failedReset access).pos
  obtain ⟨_,head⟩ := (frame a.caller).eq
  obtain ⟨_,last⟩ := back.frame.eq
  have a1 := congrArg KernelData.ttys phase.eq_tasks
  have a2 := congrArg KernelData.ttys restore.eq_tasks
  change before.external.ttys=(prepared a.caller).ttys at a1
  change resumed.ttys=k.ttys at a2
  rw [head] at a1
  have seen : before.external.tty? a.tty=some tty := by change before.external.ttys.get? _=_; rw [a1]; exact found
  rw [last]; change resumed.ttys.get? _=_
  rw [a2]
  cases effect with
  | badFd => exact False.elim (good (by decide))
  | fault => exact False.elim (good (by decide))
  | noMemory => exact False.elim (good (by decide))
  | empty zero => cases tty; simpa [zero,KernelData.tty?] using seen
  | output => exact (emitted_output seen).1

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
