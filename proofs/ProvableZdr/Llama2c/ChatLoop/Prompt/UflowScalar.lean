import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillReturn
import ProvableZdr.Llama2c.Musl.Stdio.UflowReturn

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Musl.Stdio Composition

/-- Return the reported pipe byte through __uflow's actual reader frame.
    Its seven-instruction suffix leaves the remaining FILE and queue intact. -/
theorem uflowScalarReturn {l c m inner} {s : KernelState} {o remaining}
    (child : Uflow.Reader c m inner) (abi : inner.Returns o) (guard : inner.ret = Uflow.readPC)
    (stack : List (Frame KernelData)) (frame : Uflow.ReturnFrame c o.values o.store)
    (localByte : word o.values 0 = 1 → Readable o.store (Uflow.slot c 9) 1)
    (window : PipeInputWindow l {s with external := o.store} remaining) :
    Thread.ret Img.image (Uflow.frames stack) o =
      .next (Uflow.block 3 Img.Fn.__uflow.b3 o.values o.store stack) ∧
    ∃ out, ExecWithin Img.image 7 (Uflow.block 3 Img.Fn.__uflow.b3 o.values o.store) out ∧
      c.Returns out ∧ word out.values 0 = (if word o.values 0 = 1 then
        (memLoad o.store (ReadReply.lastByte inner) 8).setWidth 64 else 0xffffffff) ∧
      out.store = o.store ∧ PipeInputWindow l {s with external := out.store} remaining := by
  refine ⟨Uflow.hardwareReturn o stack (guard ▸ abi.1),?_⟩
  obtain ⟨out,steps,back,value,store⟩ := Uflow.finish frame localByte
  have byte : ReadReply.lastByte inner = Uflow.slot c 9 := by
    unfold ReadReply.lastByte Uflow.slot
    rw [child.dest,child.count]
    bv_omega
  exact ⟨out,steps,back,byte ▸ value,store,store ▸ window⟩

end ProvableZdr.Llama2c.ChatLoop.Prompt
