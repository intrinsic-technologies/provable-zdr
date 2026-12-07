import ProvableZdr.Llama2c.ChatLoop.Output.FlushReturn
import ProvableZdr.Llama2c.ChatLoop.Output.WriterFields

import ProvableZdr.Llama2c.ChatLoop.Output.WriterBoundary

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Musl.Stdio Img StackWords
open Musl.Stdio.Fflush
set_option maxHeartbeats 800000

/-- Resolve the writer in a nonempty fflush window and retain the actual CALL
    frame for the chosen callback. -/
theorem flushToWriter {c : Call} (first : Bool) (st : List (Frame KernelData))
    (entry : Fflush.Entry c) (pending : ¬drained c.mem (fp c))
    (ptr : field c.mem (fp c) 72 64=link (WriterCase.name first)) :
    ∃ t v inner, Thread.enterFn image "fflush" c.args c.mem st=some t ∧
      Registers c v ∧ WriterChild c v (pushed c) inner ∧
      ∀ u, Thread.enterFn image (WriterCase.name first) inner.args inner.mem (writeFrames st)=some u →
        StepsLe image 18 t u := by
  obtain ⟨t,_,start,front,regs⟩ := enter entry st
  have geometry := pushFrame c
  have access := WriteRequest.fileAccessOfSpace entry.file geometry.space
  have wr := geometry.writable (entry.room.write 4 (by decide))
  obtain ⟨v,test,xr⟩ := writeTest regs access st
  have dirty : ¬drained (pushed c) (fp c) := by
    unfold drained
    rw [pushedField entry 40 64 (by decide) (by decide),pushedField entry 56 64 (by decide) (by decide)]
    exact pending
  rw [ite_eq_right dirty] at test
  have target := (pushedField entry 72 64 (by decide) (by decide)).trans ptr
  obtain ⟨inner,child,call⟩ := writerDispatch xr access first target wr st
  refine ⟨t,v,inner,start,xr,child,?_⟩
  intro u entered
  rw [entered] at call
  exact ((front.trans (StepsLe.blockAt Fflush.lookup test (by decide : max 1 (Fn.fflush.counts 2).length≤3))).trans
    (StepsLe.blockAt Fflush.lookup call (by decide : max 1 (Fn.fflush.counts 3).length≤4))).mono (by decide)

/-- Join a regular __stdio_write reply to the pending fflush return, preserving
    all saved stack words, both read cursors and timer facts on either result. -/
theorem flushAfterWriterFrame {initial c v inner kernel mid} {stackWrites fieldWrites : List Range}
    (st : List (Frame KernelData)) (entry : Fflush.Entry c) (ret : c.Returnable)
    (regs : Fflush.Registers c v) (child : WriterChild c v (pushed c) inner)
    (timers : VisitTimers initial c.mem) (read : consumed c.mem (fp c))
    (writer : WriterBoundary inner kernel mid stackWrites fieldWrites)
    (saved : ∀ i : Fflush.Slot, i.val ≤ 3 → ∀ r ∈ stackWrites, Apart inner.mem (slot c i) 8 r.1 r.2)
    (cursors : ∀ off ∈ [8,16], ∀ r ∈ fieldWrites,
      Apart inner.mem (fp c + BitVec.ofNat 64 off) 8 r.1 r.2) :
    Thread.ret image (writeFrames st) mid = .next (block 4 Fn.fflush.b4 mid.values mid.store st) ∧
    ∃ o, ExecWithin image 18 (block 4 Fn.fflush.b4 mid.values mid.store) o ∧ c.Returns o ∧
      Fflush.Result c mid o ∧ VisitTimers kernel o.store := by
  have push := pushFrame c
  have link : KeptBytes (pushed c) inner.mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ writePC
  have atWriter := writer.timers (timers.afterWrites (push.trans link))
  have view := writer.space.trans (link.space.trans push.space)
  have frame := (ExitFrame.pushed entry ret).kept link (by
    intro i hi r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' push.space (entry.room.apart i 4 (by intro eq; subst i; contradiction)))
  have restored : ExitFrame c mid.store :=
    ⟨fun i hi => ⟨(frame.read i hi).1,Accessible.of_space' writer.space (frame.read i hi).2⟩,
     fun i hi => (writer.saved (slot c i) 64 (frame.read i hi).1 (saved i hi)).trans (frame.saved i hi),frame.low⟩
  have cursor (off : Nat) (member : off ∈ [8,16]) : field mid.store (fp c) off 64 = field c.mem (fp c) off 64 := by
    have bound : off+8 ≤ fileBytes := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with rfl|rfl <;> decide
    have low := (entry.file.readAt off 8 bound (by decide)).1
    apply (writer.fields _ 64 low (cursors off member)).trans
    apply Eq.trans _ (pushedField entry off 64 bound (by decide))
    apply link.load low
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' push.space (entry.file.apartFrame (entry.apart 4) off 8 bound (by decide)).symm
  apply flushReturn st entry regs child (push.writable (entry.room.write 4 (by decide))) writer.abi atWriter restored view
  unfold consumed; rw [cursor 8 (by decide),cursor 16 (by decide)]; exact read

theorem flushAfterWriter {initial c v inner kernel mid}
    (st : List (Frame KernelData)) (entry : Fflush.Entry c) (ret : c.Returnable)
    (regs : Fflush.Registers c v) (child : WriterChild c v (pushed c) inner)
    (timers : VisitTimers initial c.mem) (read : consumed c.mem (fp c))
    (writer : WriterBoundary inner kernel mid)
    (saved : ∀ i : Fflush.Slot, i.val ≤ 3 → ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem (slot c i) 8 r.1 r.2)
    (cursors : ∀ off ∈ [8,16], ∀ r ∈ WriteRequest.preciseWrites inner,
      Apart inner.mem (fp c + BitVec.ofNat 64 off) 8 r.1 r.2) :
    Thread.ret image (writeFrames st) mid = .next (block 4 Fn.fflush.b4 mid.values mid.store st) ∧
    ∃ o, ExecWithin image 18 (block 4 Fn.fflush.b4 mid.values mid.store) o ∧ c.Returns o ∧
      Fflush.Result c mid o ∧ VisitTimers kernel o.store :=
  flushAfterWriterFrame st entry ret regs child timers read writer saved cursors

theorem flushWriterReturn {initial c v inner fd id tid s raw kernel resumed w mid}
    (st : List (Frame KernelData)) (entry : Fflush.Entry c) (ret : c.Returnable)
    (regs : Fflush.Registers c v) (child : WriterChild c v (pushed c) inner)
    (timers : VisitTimers initial c.mem) (read : consumed c.mem (fp c))
    (post : PipeWrite.Post inner fd id tid s raw kernel resumed w mid) (scratch : WriteRequest.Scratch inner)
    (saved : ∀ i : Fflush.Slot, i.val ≤ 3 → ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem (slot c i) 8 r.1 r.2)
    (cursors : ∀ off ∈ [8,16], ∀ r ∈ WriteRequest.preciseWrites inner,
      Apart inner.mem (fp c + BitVec.ofNat 64 off) 8 r.1 r.2) :
    Thread.ret image (writeFrames st) mid = .next (block 4 Fn.fflush.b4 mid.values mid.store st) ∧
    ∃ o, ExecWithin image 18 (block 4 Fn.fflush.b4 mid.values mid.store) o ∧ c.Returns o ∧
      Fflush.Result c mid o ∧ VisitTimers kernel o.store :=
  flushAfterWriter st entry ret regs child timers read (WriterBoundary.ofPost post scratch) saved cursors

end ProvableZdr.Llama2c.ChatLoop.Output
