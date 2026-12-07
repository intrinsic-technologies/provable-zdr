import ProvableZdr.Llama2c.Musl.Stdio.BufferedFrame
import ProvableZdr.Llama2c.Musl.Stdio.FgetsEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Composition

/-- Enter the linked read loop with the same unconsumed pipe suffix, even
    when an earlier read left part of the next line in the FILE buffer. -/
theorem enterPipeWindow {l : Launch} {s : KernelState} {c : Call} {remaining}
    (window : PipeInputWindow l s remaining) (memory : c.mem = s.external)
    (layout : EntryLayout c) (st : List (Frame KernelData))
    (apart : ∀ i, (field c.mem stdin 8 64).toNat+i < (field c.mem stdin 16 64).toNat →
      ∀ w ∈ StackWords.ranges c (spills c),
        Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    ∃ t v, Thread.enterFn image "fgets" c.args c.mem st = some t ∧
      StepsLe image 19 t (block 17 Fn.fgets.b17 v (pushed c) st) ∧
      Registers c v ∧ word v 12 = dest c ∧ word v 15 = 511 ∧
      PipeInputWindow l {s with external := pushed c} remaining := by
  obtain ⟨t,v,entry,path,regs,pos,cap⟩ := enter c layout st
  refine ⟨t,v,entry,path,regs,pos,cap,?_⟩
  apply window.afterWrites (W := StackWords.ranges c (spills c))
  · change KeptBytes s.external (pushed c) (StackWords.ranges c (spills c))
    rw [←memory]
    exact pushed_frame c
  · simpa only [←memory] using layout.kept 8 64 (by decide) (by decide)
  · simpa only [←memory] using layout.kept 16 64 (by decide) (by decide)
  · simpa only [←memory] using apart

theorem enterPipe {l : Launch} {s : KernelState} {c : Call} {owns files}
    (stdio : PipeStdioInv l owns files s) (memory : c.mem = s.external)
    (layout : EntryLayout c) (st : List (Frame KernelData))
    (apart : ∀ i, (field c.mem stdin 8 64).toNat+i < (field c.mem stdin 16 64).toNat →
      ∀ w ∈ StackWords.ranges c (spills c),
        Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    ∃ t v, Thread.enterFn image "fgets" c.args c.mem st = some t ∧
      StepsLe image 19 t (block 17 Fn.fgets.b17 v (pushed c) st) ∧
      Registers c v ∧ word v 12 = dest c ∧ word v 15 = 511 ∧
      ∃ used, let remaining := (Spec.Llama2c.stdin l.sys l.user).drop used
        PipeInputWindow l s remaining ∧ PipeInputWindow l {s with external := pushed c} remaining := by
  obtain ⟨used,window⟩ := stdio.input
  obtain ⟨t,v,entry,path,regs,pos,cap,next⟩ := enterPipeWindow window memory layout st apart
  exact ⟨t,v,entry,path,regs,pos,cap,used,window,next⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
