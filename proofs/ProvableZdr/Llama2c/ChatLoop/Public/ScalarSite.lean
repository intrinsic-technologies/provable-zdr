import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillRequest
import ProvableZdr.Llama2c.Musl.Stdio.UflowRead
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- The reader selected by __uflow places a scalar fd-0 request at block 9.
    Its caller stack, the captured request registers and the spilled kernel
    store are the ones handed to the syscall continuation. -/
theorem scalarSiteSegment {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {inner reader m t tid b acc} (child : Uflow.Reader inner m reader) (st : List (Frame KernelData))
    (entered : Thread.enterFn Img.image "__stdio_read" reader.args reader.mem st = some t)
    (pre : ReadRequest.Input reader (FileKind.buffer stdin .stdin) 0)
    (kernel : ∀ w regs, (ReadRequest.atSite true w (ReadRequest.prepared reader (FileKind.buffer stdin .stdin)) st).blockStep Img.image =
      .kernel regs (ReadRequest.prepared reader (FileKind.buffer stdin .stdin)) (.block "__stdio_read" 9 10 st) →
      ReadRequest.Request reader (FileKind.buffer stdin .stdin) 0 True regs →
      CallsSegment L tid obs Q b acc (ReadRequest.atSite true w (ReadRequest.prepared reader (FileKind.buffer stdin .stdin)) st)) :
    CallsSegment L tid obs Q (22+b) acc t := by
  obtain ⟨t',w,regs,entry,⟨j,hj,path⟩,step,req⟩ := ReadRequest.requestAt reader (FileKind.buffer stdin .stdin) 0 st pre
  cases Option.some.inj (entry.symm.trans entered)
  have count := child.count
  simp only [count,decide_true,ite_true] at path step req
  exact (CallsInvariant.steps (fun h => h.enterFn entered) path (kernel w regs step req)).mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Public
