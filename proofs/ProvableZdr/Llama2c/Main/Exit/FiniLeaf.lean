import ProvableZdr.Llama2c.Main.Exit.FiniNames

namespace ProvableZdr.Llama2c.Main.Exit.FiniRegion

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

private theorem block0 (π : Placement) : ExpiryLocal code (Fn._fini.b0 π) ∧ Guarded (Fn._fini.b0 π) := by
  exact ⟨by local_instructions Fn._fini.b0, by guarded_ops Fn._fini.b0⟩

theorem finiLeaf : CheckedFunction count "_fini" := by
  have entry : image.entry "_fini" = some ⟨Fn._fini.fn,place__fini⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn._fini.fn,place__fini⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="_fini")) rfl
  apply checkFunction (limit:=3) entry
  · intro b body found
    have listed : ([Fn._fini.b0 place__fini] : List (Body KernelData))[b]? = some body := by
      rw [← Table.get?_ofList]
      exact found
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp listed
    change b < 1 at lt
    obtain rfl : b=0 := by omega
    change some (Fn._fini.b0 place__fini) = some body at found
    cases found
    exact ⟨by decide,by decide,rfl,block0 _⟩
  · delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
    simp only [←Array.findSome?_toList]
    decide +kernel

end ProvableZdr.Llama2c.Main.Exit.FiniRegion
