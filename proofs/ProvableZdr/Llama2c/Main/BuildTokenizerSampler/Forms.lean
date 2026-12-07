import ProvableZdr.Spec.Llama2c.EngineRules
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Linux.Decode

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option Elab.async false

namespace Forms
noncomputable def fetchWindow (pc : BitVec 64) : ByteArray :=
  ⟨((List.range 15).map (fun i => Img.load1Section.bytes.getD (pc.toNat-0x401000+i))).toArray⟩

def clean : Except String X86.Syntax.Form → Bool
  | .ok f => !Forbidden f
  | .error _ => false

noncomputable def table (e : Entry KernelData) :=
  (0::Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    let pc := e.place.base+BitVec.ofNat 64 off
    decide (0x401000≤pc.toNat ∧ pc.toNat+15≤0x401000+69718) &&
      clean (X86.Decode.selectForm features64 (fetchWindow pc))

theorem mainTable : table ⟨Img.Fn.main.fn,Img.place_main⟩=true := by
  delta table X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

theorem strcmpTable : table ⟨Img.Fn.strcmp.fn,Img.place_strcmp⟩=true := by
  delta table X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

end Forms
end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
