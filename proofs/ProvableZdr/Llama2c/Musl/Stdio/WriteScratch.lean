import ProvableZdr.Llama2c.Musl.Stdio.WriteAfter

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords

def linkSlot (c : Call) := c.rsp-104-8
noncomputable def errnoRanges (c : Call) : List Range :=
  [(linkSlot c,8),(linkSlot c-16,8),(linkSlot c-32,8),(Musl.errnoSlot (prepared c) (word c.args 53),4)]

/-- Geometry of the normalizer's stack and the thread's errno word, before the
syscall. The precondition is independent of the eventual reply and its registers. -/
structure Scratch (c : Call) : Prop where
  normal : ∀ u : Regs, word u 4=linkSlot c → word u 53=word c.args 53 → Musl.SyscallRetErrorOk image.code (u,prepared c)
  fs : Readable (prepared c) (word c.args 53) 8
  fsApart : Apart (prepared c) (word c.args 53) 8 (linkSlot c) 8
  separate : ∀ i : Slot, i.val≤6 ∨ i=8 ∨ i=12 → ∀ r∈errnoRanges c, Apart (prepared c) (slot c i) 8 r.1 r.2

theorem errnoRoom {u : Regs} {a b} (room : Musl.SyscallRetErrorOk image.code (u,a))
    (view : Memory.space b=Memory.space a) (slot : Musl.errnoSlot b (word u 53)=Musl.errnoSlot a (word u 53)) :
    Musl.SyscallRetErrorOk image.code (u,b) := by
  have rd {p n} (h : Readable a p n) : Readable b p n := ⟨h.1,Accessible.of_space' view h.2⟩
  have wr {p n} (h : Writable image.code a p n) : Writable image.code b p n :=
    ⟨h.1,Accessible.of_space' view h.2.1,fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  have apart {rs ws} (h : Musl.ApartAll a rs ws) : Musl.ApartAll b rs ws :=
    fun p hp r hr => Apart.of_space' view (h p hp r hr)
  refine ⟨room.codeLow,⟨wr room.saved.1,rd room.saved.2⟩,⟨wr room.link.1,rd room.link.2⟩,rd room.fs,?_,
    apart room.savedApart,apart room.linkApart,?_⟩
  · change Writable image.code b (Musl.errnoSlot b (word u 53)) 4
    rw [slot]; exact wr room.slot
  · change Musl.ApartAll b _ [(Musl.errnoSlot b (word u 53),4)]
    rw [slot]; exact apart room.slotApart

private theorem Scratch.errnoAddress {c v m} (h : Scratch c) (sp : word v 4=c.rsp-104)
    (fs : word v 53=word c.args 53) (hs : m.currentSpace?=(prepared c).currentSpace?)
    (hb : m.backing=(prepared c).backing) :
    Musl.errnoSlot (spilled v m) (word v 53)=Musl.errnoSlot (prepared c) (word c.args 53) := by
  have view : Memory.space m=Memory.space (prepared c) := congrArg (·.getD {}) hs
  have addr : word v 4-8=linkSlot c := by rw [sp]; rfl
  have store := KeptBytes.store m (word v 4-8) link
  have readFS : Readable m (word v 53) 8 := fs ▸ ⟨h.fs.1,Accessible.of_space' view h.fs.2⟩
  have keptFS : memLoad (spilled v m) (word v 53) 64=memLoad m (word v 53) 64 := by
    apply store.load readFS.1
    intro r mem; rw [List.mem_singleton] at mem; subst r
    rw [fs,addr]; exact Apart.of_space' view h.fsApart
  unfold Musl.errnoSlot; rw [keptFS,Musl.memLoad_of_memory hs hb,fs]

theorem Scratch.replyRanges {c v m} (h : Scratch c) (sp : word v 4=c.rsp-104)
    (fs : word v 53=word c.args 53) (hs : m.currentSpace?=(prepared c).currentSpace?)
    (hb : m.backing=(prepared c).backing) : ∀ r∈replyWrites v m, r∈errnoRanges c := by
  have addr : word v 4-8=linkSlot c := by rw [sp]; rfl
  have errno := h.errnoAddress sp fs hs hb
  intro r mem
  unfold replyWrites at mem
  split at mem
  · simpa only [normalRanges,addr,errno,errnoRanges] using mem
  · rw [List.mem_singleton] at mem; subst r
    rw [addr]; exact List.mem_cons_self

/-- The same concrete scratch geometry works after the two VM phase changes
and the tty outcome, including the return-address write before __syscall_ret. -/
theorem Scratch.resume {c fd v m} (h : Scratch c) (pre : Input c fd)
    (sp : word v 4=c.rsp-104) (fs : word v 53=word c.args 53)
    (hs : m.currentSpace?=(prepared c).currentSpace?) (hb : m.backing=(prepared c).backing) :
    NormalReady v m ∧ ∀ i : Slot, i.val≤6 ∨ i=8 ∨ i=12 → ∀ r∈replyWrites v m, Apart m (slot c i) 8 r.1 r.2 := by
  have view : Memory.space m=Memory.space (prepared c) := congrArg (·.getD {}) hs
  have original := view.trans (frame c).space
  have addr : word v 4-8=linkSlot c := by rw [sp]; rfl
  have loc : word v 4-8=slot c (14 : Slot) := by rw [sp]; change c.rsp-104-8=c.rsp-112; bv_omega
  have store := KeptBytes.store m (word v 4-8) link
  have errno := h.errnoAddress sp fs hs hb
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [loc]; exact ⟨(pre.room.read 14).1,Accessible.of_space' original (pre.room.read 14).2⟩
  · rw [loc]; have write := pre.room.write 14 (by decide)
    exact ⟨write.1,Accessible.of_space' original write.2.1,fun x hx => Apart.of_space' original (write.2.2 x hx)⟩
  · intro _ u rsp tls
    apply errnoRoom (h.normal u (rsp.trans addr) (tls.trans fs)) (store.space.trans view)
    rw [tls]; exact errno.trans (congrArg (Musl.errnoSlot (prepared c)) fs.symm)
  · intro i safe r mem
    apply Apart.of_space' view
    exact h.separate i safe r (h.replyRanges sp fs hs hb r mem)

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
