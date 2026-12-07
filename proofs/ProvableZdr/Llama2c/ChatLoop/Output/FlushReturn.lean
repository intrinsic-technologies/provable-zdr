import ProvableZdr.Llama2c.ChatLoop.Output.VisitTimers
import ProvableZdr.Llama2c.Musl.Stdio.FflushPending

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Musl.Stdio Img
open Musl.Stdio.Fflush

/-- Return from the installed writer to this fflush caller. A failed flush
    leaves the FILE at the callback result; a successful flush clears it. -/
theorem flushReturn {initial c v inner mid} (st : List (Frame KernelData)) (entry : Fflush.Entry c)
    (regs : Fflush.Registers c v) (child : WriterChild c v (pushed c) inner)
    (slot : Writable code (pushed c) (childSlot c) 8) (abi : inner.Returns mid)
    (timers : VisitTimers initial mid.store) (frame : ExitFrame c mid.store)
    (view : Memory.space mid.store = Memory.space c.mem) (read : consumed mid.store (fp c)) :
    Thread.ret image (writeFrames st) mid = .next (block 4 Fn.fflush.b4 mid.values mid.store st) ∧
    ∃ o, ExecWithin image 18 (block 4 Fn.fflush.b4 mid.values mid.store) o ∧ c.Returns o ∧
      Fflush.Result c mid o ∧ VisitTimers initial o.store := by
  refine ⟨child.retStep slot abi st,?_⟩
  have file := WriteRequest.fileAccessOfSpace entry.file view
  obtain ⟨w,test,wr⟩ := writerTest (child.resume regs abi) file
  by_cases zero : failed mid.store (fp c)
  · rw [ite_eq_left zero] at test
    obtain ⟨o,path,ret,value,store⟩ := errorReturn wr frame
    have chain := (StepsLe.blockAt Fflush.lookup test (by decide : max 1 (Fn.fflush.counts 4).length ≤ 2)).exec path
    exact ⟨o,chain.mono (by decide),ret,.error zero value store,store ▸ timers⟩
  · rw [ite_eq_right zero] at test
    obtain ⟨o,path,ret,value,store⟩ := clearReturn entry frame view wr read
    have chain := (StepsLe.blockAt Fflush.lookup test (by decide : max 1 (Fn.fflush.counts 4).length ≤ 2)).exec path
    exact ⟨o,chain,ret,.success zero value store (store ▸ reset file),store ▸ timers.afterWrites (clearFrame ..)⟩

end ProvableZdr.Llama2c.ChatLoop.Output
