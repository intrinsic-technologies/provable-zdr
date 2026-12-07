import ProvableZdr.Llama2c.Musl.Stdio.FflushWriter
import ProvableZdr.Llama2c.Musl.Stdio.WriterPrecise

namespace ProvableZdr.Llama2c.Musl.Stdio.Fflush
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure PendingRoom (c : Call) (first : Bool) : Prop where
  entry : Entry c
  ret : c.Returnable
  pending : ¬drained c.mem (fp c)
  read : consumed c.mem (fp c)
  target : field c.mem (fp c) 72 64=link (WriterCase.name first)
  callback : ∀ v inner, Registers c v → WriterChild c v (pushed c) inner →
    ∃ a : WriterCase.Activation first, WriterCase.caller first a=inner ∧ WriterCase.ready first a
  saved : ∀ v (a : WriterCase.Activation first), Registers c v → WriterChild c v (pushed c) (WriterCase.caller first a) →
    ∀ i : Slot, i.val≤3 → WriterCase.Away first a (slot c i) 8
  cursors : ∀ v (a : WriterCase.Activation first), Registers c v → WriterChild c v (pushed c) (WriterCase.caller first a) →
    ∀ off∈[8,16], WriterCase.PreciseAway first a (fp c+BitVec.ofNat 64 off) 8

theorem WriterChild.guard {c v m inner} (child : WriterChild c v m inner) (wr : Writable code m (childSlot c) 8) : inner.ret=writePC := by
  unfold Call.ret; rw [child.memory,child.stack]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr

theorem WriterChild.resume {c v m inner o} (child : WriterChild c v m inner) (r : Registers c v)
    (abi : inner.Returns o) : Registers c o.values := by
  have k := child.saved.trans abi.2.2
  refine ⟨⟨?_,k.2.2.2.1.trans r.r13,k.2.2.2.2.1.trans r.r14,k.2.2.2.2.2.1.trans r.r15,k.2.2.2.2.2.2.trans r.ctrl⟩,
    k.1.trans r.pointer,k.2.1.trans r.unlocked⟩
  rw [abi.2.1,child.stack]; unfold childSlot slot; dsimp; bv_omega

theorem PendingRoom.afterWriter {c first v a mid rs} (h : PendingRoom c first) (live : Registers c v)
    (child : WriterChild c v (pushed c) (WriterCase.caller first a)) (ready : WriterCase.ready first a)
    (body : WriterCase.post first a mid rs) : ExitFrame c mid.store ∧ Memory.space mid.store=Memory.space c.mem ∧ consumed mid.store (fp c) := by
  have keep := WriterCase.keeps ready body
  have link : KeptBytes (pushed c) (WriterCase.caller first a).mem [(childSlot c,8)] :=
    child.memory ▸ KeptBytes.store _ _ writePC
  have view := (pushFrame c).space
  have frame := (ExitFrame.pushed h.entry h.ret).kept link (by
    intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' view (h.entry.room.apart i 4 (by intro eq; subst i; contradiction)))
  refine ⟨⟨?_,?_,frame.low⟩,keep.1.trans (link.space.trans view),?_⟩
  · intro i hi; exact ⟨(frame.read i hi).1,Accessible.of_space' keep.1 (frame.read i hi).2⟩
  · intro i hi; exact (keep.2 (slot c i) 64 (frame.read i hi).1 (h.saved v a live child i hi)).trans (frame.saved i hi)
  · have readCursor (off : Nat) (member : off∈[8,16]) : field mid.store (fp c) off 64=field c.mem (fp c) off 64 := by
      have bound : off+8≤fileBytes := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with rfl|rfl <;> decide
      have low := (h.entry.file.readAt off 8 bound (by decide)).1
      apply ((WriterCase.preciseLoad ready body).2 _ 64 low (h.cursors _ _ live child _ member)).trans
      apply Eq.trans _ (pushedField h.entry off 64 bound (by decide))
      apply link.load low
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' view (h.entry.file.apartFrame (h.entry.apart 4) off 8 bound (by decide)).symm
    unfold consumed; rw [readCursor 8 (by decide),readCursor 16 (by decide)]; exact h.read

end ProvableZdr.Llama2c.Musl.Stdio.Fflush
