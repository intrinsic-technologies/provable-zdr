import ProvableZdr.Llama2c.Main.Exit.FiniNames

namespace ProvableZdr.Llama2c.Main.Exit.FiniRegion

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

private theorem block0 (π : Placement) : ExpiryLocal code (Fn.deregister_tm_clones.b0 π) ∧ Guarded (Fn.deregister_tm_clones.b0 π) := by
  exact ⟨by local_instructions Fn.deregister_tm_clones.b0, by guarded_ops Fn.deregister_tm_clones.b0⟩

private theorem block1 (π : Placement) : ExpiryLocal code (Fn.deregister_tm_clones.b1 π) ∧ Guarded (Fn.deregister_tm_clones.b1 π) := by
  exact ⟨by local_instructions Fn.deregister_tm_clones.b1, by guarded_ops Fn.deregister_tm_clones.b1⟩

private theorem block2 (π : Placement) : ExpiryLocal code (Fn.deregister_tm_clones.b2 π) ∧ Guarded (Fn.deregister_tm_clones.b2 π) := by
  exact ⟨by local_instructions Fn.deregister_tm_clones.b2, by guarded_ops Fn.deregister_tm_clones.b2⟩

private theorem block3 (π : Placement) : ExpiryLocal code (Fn.deregister_tm_clones.b3 π) ∧ Guarded (Fn.deregister_tm_clones.b3 π) := by
  exact ⟨by local_instructions Fn.deregister_tm_clones.b3, by guarded_ops Fn.deregister_tm_clones.b3⟩

theorem deregister : CheckedFunction count "deregister_tm_clones" := by
  have entry : image.entry "deregister_tm_clones" = some ⟨Fn.deregister_tm_clones.fn,place_deregister_tm_clones⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.deregister_tm_clones.fn,place_deregister_tm_clones⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="deregister_tm_clones")) rfl
  apply checkFunction (limit:=9) entry
  · intro b body found
    have listed : ([Fn.deregister_tm_clones.b0 place_deregister_tm_clones, Fn.deregister_tm_clones.b1 place_deregister_tm_clones, Fn.deregister_tm_clones.b2 place_deregister_tm_clones, Fn.deregister_tm_clones.b3 place_deregister_tm_clones] : List (Body KernelData))[b]? = some body := by
      rw [← Table.get?_ofList]
      exact found
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp listed
    change b < 4 at lt
    rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl | rfl | rfl | rfl
    · change some (Fn.deregister_tm_clones.b0 place_deregister_tm_clones) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block0 _⟩
    · change some (Fn.deregister_tm_clones.b1 place_deregister_tm_clones) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block1 _⟩
    · change some (Fn.deregister_tm_clones.b2 place_deregister_tm_clones) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block2 _⟩
    · change some (Fn.deregister_tm_clones.b3 place_deregister_tm_clones) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block3 _⟩
  · delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
    simp only [←Array.findSome?_toList]
    decide +kernel

end ProvableZdr.Llama2c.Main.Exit.FiniRegion
