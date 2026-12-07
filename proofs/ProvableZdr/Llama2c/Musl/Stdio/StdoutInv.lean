import ProvableZdr.Llama2c.Musl.Stdio.StdoutPrefix
import ProvableZdr.Llama2c.Musl.Stdio.WriteInv

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Persistent (a : Activation) (s : Session) (files : List OpenFileSlot) : Prop where
  output : word a.caller.args 7=stdout
  stack : StackClear a.caller
  other : OutputRetained a.caller.mem (word a.caller.args 7) files (writes a.caller)
  regular : ∀ tid before raw k m, AfterIoctl a.caller a.space tid before raw k m → ∀ inner,
    Child a.caller raw m inner → WriteRequest.Persistent (writer a inner) s files

theorem Child.stream {a : Activation} {tid before raw k m inner} (io : AfterIoctl a.caller a.space tid before raw k m)
    (sub : Child a.caller raw m inner) (r : Ready a) (g : StackClear a.caller) :
    FileRep inner.mem (word a.caller.args 7) .stdout := by
  have old := r.file
  have view := (r.childMemory io sub).2.1
  have rd {p n} (x : Readable a.caller.mem p n) : Readable inner.mem p n := ⟨x.1,Accessible.of_space' view x.2⟩
  have wr {p n} (x : Writable code a.caller.mem p n) : Writable code inner.mem p n :=
    ⟨x.1,Accessible.of_space' view x.2.1,fun w hw => Apart.of_space' view (x.2.2 w hw)⟩
  have keep (off bits : Nat) (h : 0<bits/8 ∧ off+bits/8≤fileBytes ∧ (off+bits/8≤72 ∨ 80≤off) ∧ (off+bits/8≤144 ∨ 148≤off)) :=
    sub.field io r g off bits h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨old.nonnull,rd old.readable,wr old.writable,(keep 120 32 (by decide)).trans old.descriptor,
    (keep 168 64 (by decide)).trans old.getlnUnused,(keep 140 32 (by decide)).trans old.lock,
    (fun err => nomatch err),?_,?_,
    (keep 88 64 (by decide)).trans old.buf,(keep 96 64 (by decide)).trans old.size,old.bufLow,rd old.bufRead,wr old.bufWrite,?_,?_,?_,?_⟩
  · rw [keep 0 32 (by decide)]; exact old.flags
  · exact ⟨(keep 24 64 (by decide)).trans old.callbacks.1,(keep 80 64 (by decide)).trans old.callbacks.2.1,
      (keep 64 64 (by decide)).trans old.callbacks.2.2.1,.inr (sub.callback io r g)⟩
  · rw [keep 8 64 (by decide),keep 16 64 (by decide)]; exact old.readBounds
  · rw [keep 56 64 (by decide),keep 40 64 (by decide),keep 32 64 (by decide)]; exact old.writeBounds
  · intro ne; contradiction
  · rw [keep 8 64 (by decide),keep 16 64 (by decide)]; exact old.noPendingRead

/-- The first stdout write installs the ordinary callback, leaves the input
queue intact and charges the new vector against the caller's output budget. -/
theorem Post.preserve {a o rs s H files phase} (post : Post a o rs) (r : Ready a) (g : Persistent a s files)
    (inv : StdioInv s (FileHeap.owns H) files phase a.caller.mem)
    (room : written s a.caller.mem+pending a.caller.mem stdout+pending a.caller.mem stderr+(word a.caller.args 2).toNat≤Spec.Llama2c.outMax) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  obtain ⟨_,before,_,tid,raw,k,m,inner,mid,_,_,_,io,sub,body,_,store⟩ := post
  obtain ⟨table,descs,ttys⟩ := sub.kernel io r.window
  have writeEq : written s inner.mem=written s a.caller.mem := by unfold written KernelData.tty?; rw [ttys]
  have new := sub.stream io r g.stack
  have winEq : pending inner.mem (word a.caller.args 7)=pending a.caller.mem (word a.caller.args 7) := by
    unfold pending; rw [sub.field io r g.stack 40 64 (by decide) (by decide) (by decide) (by decide),
      sub.field io r g.stack 56 64 (by decide) (by decide) (by decide) (by decide)]
  have seen : StdioInv s (FileHeap.owns H) files phase inner.mem := by
    apply preserveOutputState (n:=0) inv (r.childMemory io sub).2.1 (fun low apart => sub.prefixLoad io r.window _ _ low apart)
      ?_ ?_ g.other (.inl g.output) ?_ (by rw [writeEq,winEq]; omega) (by simpa using inv.budget)
    · intro fd target old; obtain ⟨tab,d,opened,selected,atFd,found,t⟩ := old
      exact ⟨tab,d,opened,table.trans selected,atFd,descs ▸ found,t⟩
    · obtain ⟨tty,found,can,queue⟩ := inv.queue
      exact ⟨tty,(congrArg (fun ts => ts.get? s.pty) ttys).trans found,can,queue⟩
    · intro kind old which
      rcases which with rfl|rfl
      · exact new
      · have impossible := old.descriptor.symm.trans r.file.descriptor
        contradiction
  have other (off : Nat) (hi : off+8≤fileBytes) : field inner.mem stderr off 64=field a.caller.mem stderr off 64 := by
    have low := inv.staticErr.readable.1
    have addr := toNat_add_ofNat low (show off<fileBytes by omega)
    apply sub.prefixLoad io r.window _ _ (by rw [addr]; omega)
    intro w hw
    have apart := g.other.other stderr (by decide) (by rw [g.output]; decide) w hw
    exact (apart.symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  have errEq : pending inner.mem stderr=pending a.caller.mem stderr := by unfold pending; rw [other 40 (by decide),other 56 (by decide)]
  rw [store]
  apply body.preserve (r.child _ _ _ _ _ io _ sub).1 (g.regular _ _ _ _ _ io _ sub) seen
  change written s inner.mem+pending inner.mem stdout+pending inner.mem stderr+(word inner.args 2).toNat≤_
  rw [g.output] at winEq
  rwa [writeEq,winEq,errEq,sub.count]

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
