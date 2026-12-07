import ProvableZdr.Llama2c.Musl.Stdio.FgetsDrain
import ProvableZdr.Llama2c.Musl.Stdio.ReadBuffered

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs Musl.Stdio Composition
open Musl.Stdio.Fgets

/-- Complete a buffered LF hit at block 21. Only bytes through the LF are
    consumed. The following FILE bytes still precede the queued pipe bytes. -/
theorem bufferedLineReturn {l c v filled} {s : KernelState} {used suffix remaining : List UInt8}
    (room : LineRoom c s.external) (frame : ExitFrame c s.external) (regs : Registers c v)
    (view : BufferedBytes s.external (used ++ suffix))
    (input : used ++ suffix ++ Spec.Llama2c.pipeBytes s l.ports.source = used ++ remaining)
    (pos : word v 12 = (part .dst filled 1).ptr c) (amount : word v 5 = BitVec.ofNat 64 used.length)
    (fits : filled < 512)
    (apart : ∀ i < suffix.length, ∀ w ∈ sliceRanges c [cursorPos,part .dst filled 1],
      Apart s.external ((field s.external stdin 8 64 + BitVec.ofNat 64 used.length) + BitVec.ofNat 64 i) 1 w.1 w.2) :
    ∃ o, ExecWithin Img.image 15 (block 21 Img.Fn.fgets.b21 v s.external) o ∧ c.Returns o ∧
      word o.values 0 = dest c ∧ memLoad o.store ((part .dst filled 1).ptr c) 8 = 0 ∧
      KeptBytes s.external o.store (sliceRanges c [cursorPos,part .dst filled 1]) ∧
      PipeInputWindow l {s with external := o.store} remaining := by
  obtain ⟨o,path,abi,result,nul,buffer,kept⟩ := finishBufferedWindow room frame regs view pos amount fits apart
  refine ⟨o,path,abi,result,nul,kept,PipeInputWindow.afterCopy input buffer ?_⟩
  obtain ⟨_,eq⟩ := kept.eq
  rw [eq]
  rfl

end ProvableZdr.Llama2c.ChatLoop.Prompt
