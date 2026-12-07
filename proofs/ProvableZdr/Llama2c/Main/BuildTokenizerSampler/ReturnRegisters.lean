import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 24000

/-- The physical RAX, RBX, RSP, RBP, R12–R14, DF, MXCSR and FS base used by main.
Every function in this image has these bits in its native return mask. -/
def mainReturnMask : Nat := 0x20008000407039

private theorem returnMaskOK : Img.entries.all (fun e => maskLe mainReturnMask e.func.sig.ret)=true := by
  decide +kernel

/-- Observe the same RET instruction with an empty lifted stack. Its machine
successor is unchanged. The callee return mask exposes R13 even when it is dead
at the caller's next instruction (main block 21). -/
theorem physicalReturnRegisters {tid x z u stack o inputs}
    (active : AtThread tid x u) (ret : ReturnThread Img.image stack o u)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run inputs)=.next z []) :
    RegsAt mainReturnMask o.values z.machine := by
  let bare := {u with stack:=[]}
  have source := active.relation
  have related : ThreadRel Img.instrs mainReturnMask bare x.machine := by
    refine ⟨?_,source.store,source.ready,source.code⟩
    obtain ⟨e,entry,body,is,blockCode,pos,code,counts,lock,rip,regs,bytes,linked,_⟩ := source.boundary
    have mem : e∈Img.entries := (Image.ofList_entry_eq_some entry).1
    exact ⟨e,entry,body,is,blockCode,pos,code,counts,lock,rip,regs,bytes,linked,
      .nil (List.all_eq_true.mp returnMaskOK e mem)⟩
  have final : ReturnThread Img.image [] o bare := by
    obtain ⟨f,found,last,_,result⟩ := ret
    exact ⟨f,found,last,rfl,result⟩
  have done_ : bare.step Img.image=.done o := final.step
  obtain ⟨_,_,run⟩ := Img.instrs.step_done related done_
  obtain ⟨actual,next,_,_,registers⟩ := run inputs
  rw [(step_next go).1] at next
  cases next
  exact registers.regs

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
