import ProvableZdr.Llama2c.ChatLoop.Output.VisitTimers
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Fwrite
import ProvableZdr.Llama2c.Musl.Stdio.PutcharOverflow

import ProvableZdr.Llama2c.ChatLoop.Output.WriterBoundary

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Musl.Stdio Img StackWords
open Musl.Stdio.Overflow
set_option maxHeartbeats 800000

/-- Follow putchar's tail call and the selected FILE callback pointer on the
    same hardware stack. The writer may be the original or installed callback. -/
theorem putcharToWriter {p : Call} (first : Bool) (st : List (Frame KernelData))
    (room : Putchar.SlowRoom p) (layout : ∀ c, Putchar.Tail p c →
      Overflow.Entry c ∧ Towrite.denied (memLoad c.mem (fp c) 32)=false ∧
      Overflow.flush c ∧ field (setup c) (fp c) 72 64=link (WriterCase.name first)) :
    ∃ t c v inner, Thread.enterFn image "putchar" p.args p.mem st=some t ∧
      Putchar.Tail p c ∧ Live c v ∧ WriterChild c v (setup c) inner ∧
      ∀ u, Thread.enterFn image (WriterCase.name first) inner.args inner.mem (writeFrames st)=some u →
        StepsLe image 54 t u := by
  obtain ⟨t,c,start,outer,toOverflow⟩ := Putchar.dispatch room.file room.rep room.slow st
  obtain ⟨entry,allowed,send,target⟩ := layout c outer
  obtain ⟨ov,v,ovEntry,front,live,_⟩ := choose entry allowed st
  rw [ite_eq_left send] at front
  have geometry := setupFrame c
  have wr := geometry.writable (entry.room.write 4 (by decide))
  have access := WriteRequest.fileAccessOfSpace entry.file geometry.space
  obtain ⟨inner,child,call⟩ := writerDispatch live access first target wr st
  refine ⟨t,c,v,inner,start,outer,live,child,?_⟩
  intro u entered
  rw [entered] at call
  exact (((toOverflow ov ovEntry).trans front).trans
    (StepsLe.blockAt Overflow.lookup call (by decide : max 1 (Fn.__overflow.counts 8).length≤4))).mono (by decide)

/-- A regular writer returns to __overflow on putchar's tail call. Its
    actual RAX selects the saved byte or EOF, including for a failed writev. -/
theorem putcharAfterWriterFrame {initial p c v inner kernel mid} {stackWrites fieldWrites : List Range}
    (st : List (Frame KernelData)) (tail : Putchar.Tail p c) (entry : Overflow.Entry c)
    (live : Overflow.Live c v) (child : WriterChild c v (setup c) inner)
    (timers : VisitTimers initial c.mem)
    (writer : WriterBoundary inner kernel mid stackWrites fieldWrites)
    (saved : ∀ i : Overflow.Slot, i.val ≤ 1 → ∀ r ∈ stackWrites, Apart inner.mem (slot c i) 8 r.1 r.2)
    (byteAway : ∀ r ∈ stackWrites, Apart inner.mem (byteSlot c) 1 r.1 r.2) :
    Thread.ret image (writeFrames st) mid = .next (block 9 Fn.__overflow.b9 mid.values mid.store st) ∧
    ∃ o, ExecWithin image 7 (block 9 Fn.__overflow.b9 mid.values mid.store) o ∧ p.Returns o ∧
      word o.values 0 = (if word mid.values 0 = 1 then Putchar.value p else 0xffffffff) ∧
      o.store = mid.store ∧ VisitTimers kernel o.store := by
  have setupMem := setupFrame c
  have link : KeptBytes (setup c) inner.mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ writePC
  have timed := writer.timers (timers.afterWrites (setupMem.trans link))
  have atCall := entry.exitSetup.kept link (by
    intro i hi r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' setupMem.space (entry.room.apart i 4 (by intro eq; subst i; contradiction))) (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' setupMem.space (entry.slotByte 4 (by decide)).symm)
  have exit : ExitFrame c mid.store :=
    ⟨fun i hi => ⟨(atCall.read i hi).1,Accessible.of_space' writer.space (atCall.read i hi).2⟩,
     fun i hi => (writer.saved _ 64 (atCall.read i hi).1 (saved i hi)).trans (atCall.word i hi),atCall.low,
     ⟨atCall.byteRead.1,Accessible.of_space' writer.space atCall.byteRead.2⟩,
     (writer.saved _ 8 atCall.byteRead.1 byteAway).trans atCall.byteVal⟩
  refine ⟨child.retStep (setupMem.writable (entry.room.write 4 (by decide))) writer.abi st,?_⟩
  obtain ⟨z,test,regs⟩ := replyTest (child.resume live writer.abi)
  by_cases one : word mid.values 0 = 1
  · rw [ite_eq_left one] at test
    obtain ⟨o,path,abi,value,store⟩ := sentReturn regs exit
    have chain := (StepsLe.blockAt Overflow.lookup test (by decide : max 1 (Fn.__overflow.counts 9).length ≤ 2)).exec path
    exact ⟨o,chain.mono (by decide),tail.returned abi,by simpa only [if_pos one] using value.trans tail.returnByte,store,store ▸ timed⟩
  · rw [ite_eq_right one] at test
    obtain ⟨o,path,abi,value,store⟩ := failedReturn regs exit
    have chain := (StepsLe.blockAt Overflow.lookup test (by decide : max 1 (Fn.__overflow.counts 9).length ≤ 2)).exec path
    exact ⟨o,chain,tail.returned abi,by simpa only [if_neg one] using value,store,store ▸ timed⟩

theorem putcharAfterWriter {initial p c v inner kernel mid}
    (st : List (Frame KernelData)) (tail : Putchar.Tail p c) (entry : Overflow.Entry c)
    (live : Overflow.Live c v) (child : WriterChild c v (setup c) inner)
    (timers : VisitTimers initial c.mem)
    (writer : WriterBoundary inner kernel mid)
    (saved : ∀ i : Overflow.Slot, i.val ≤ 1 → ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem (slot c i) 8 r.1 r.2)
    (byteAway : ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem (byteSlot c) 1 r.1 r.2) :
    Thread.ret image (writeFrames st) mid = .next (block 9 Fn.__overflow.b9 mid.values mid.store st) ∧
    ∃ o, ExecWithin image 7 (block 9 Fn.__overflow.b9 mid.values mid.store) o ∧ p.Returns o ∧
      word o.values 0 = (if word mid.values 0 = 1 then Putchar.value p else 0xffffffff) ∧
      o.store = mid.store ∧ VisitTimers kernel o.store :=
  putcharAfterWriterFrame st tail entry live child timers writer saved byteAway

theorem putcharWriterReturn {initial p c v inner fd id tid s raw kernel resumed w mid}
    (st : List (Frame KernelData)) (tail : Putchar.Tail p c) (entry : Overflow.Entry c)
    (live : Overflow.Live c v) (child : WriterChild c v (setup c) inner)
    (timers : VisitTimers initial c.mem)
    (post : PipeWrite.Post inner fd id tid s raw kernel resumed w mid) (scratch : WriteRequest.Scratch inner)
    (saved : ∀ i : Overflow.Slot, i.val ≤ 1 → ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem (slot c i) 8 r.1 r.2)
    (byteAway : ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem (byteSlot c) 1 r.1 r.2) :
    Thread.ret image (writeFrames st) mid = .next (block 9 Fn.__overflow.b9 mid.values mid.store st) ∧
    ∃ o, ExecWithin image 7 (block 9 Fn.__overflow.b9 mid.values mid.store) o ∧ p.Returns o ∧
      word o.values 0 = (if word mid.values 0 = 1 then Putchar.value p else 0xffffffff) ∧
      o.store = mid.store ∧ VisitTimers kernel o.store :=
  putcharAfterWriter st tail entry live child timers (WriterBoundary.ofPost post scratch) saved byteAway

end ProvableZdr.Llama2c.ChatLoop.Output
