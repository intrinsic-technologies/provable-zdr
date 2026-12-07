import ProvableZdr.Llama2c.Musl.Stdio.WriteInvTarget
import ProvableZdr.Llama2c.Musl.Stdio.OutputChange

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Persistent (a : Activation) (s : Session) (files : List OpenFileSlot) : Prop where
  tty : a.tty=s.pty
  output : file a.caller=stdout ∨ file a.caller=stderr
  err : ∀ w∈errnoRanges a.caller, Apart a.caller.mem (file a.caller) fileBytes w.1 w.2
  other : OutputRetained a.caller.mem (file a.caller) files (footprint a.caller)

/-- The ordinary write callback keeps StdioInv for every accepted decision.
Its pending bytes are either delivered or discarded on error. Only the new
caller vector needs additional headroom in the output budget. -/
theorem Post.preserve {a o rs s H files phase} (post : Post a o rs) (ready : Ready a) (g : Persistent a s files)
    (inv : StdioInv s (FileHeap.owns H) files phase a.caller.mem)
    (room : written s a.caller.mem+pending a.caller.mem stdout+pending a.caller.mem stderr+(count a.caller).toNat≤Spec.Llama2c.outMax) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  obtain ⟨abi,view,_,load⟩ := post.boundary ready
  obtain ⟨table,opened,tty⟩ := post.kernel
  obtain ⟨old,found,canonical,queue⟩ := inv.queue
  have next := tty old (g.tty ▸ found)
  rw [g.tty] at next
  have entry : ∃ kind, FileRep a.caller.mem (file a.caller) kind ∧ (kind=.stdout ∨ kind=.stderr) := by
    rcases g.output with eq|eq
    · exact ⟨.stdout,eq ▸ inv.staticOut,.inl rfl⟩
    · exact ⟨.stderr,eq ▸ inv.staticErr,.inr rfl⟩
  obtain ⟨kind,represented,which⟩ := entry
  apply preserveOutputState inv view (fun lo sep => load _ _ lo sep) ?_ ?_ g.other g.output
    (fun f k => (post.stream ready f k g.err).1) ?_ room
  · intro fd target d
    obtain ⟨tab,entry,file,selected,atFd,atId,t⟩ := d
    exact ⟨tab,entry,file,table.trans selected,atFd,opened ▸ atId,t⟩
  · rcases next with same|out
    · exact ⟨old,same,canonical,queue⟩
    · exact ⟨_,out,canonical,queue⟩
  · have limit := post.budget g.tty found
    unfold byteCount at limit; rw [bufferedCount represented] at limit
    rw [(post.stream ready represented which g.err).2]; omega

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
