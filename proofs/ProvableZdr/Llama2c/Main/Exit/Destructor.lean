import ProvableZdr.Llama2c.Main.Exit.FiniNames

namespace ProvableZdr.Llama2c.Main.Exit.FiniRegion

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

private theorem block0 (π : Placement) : ExpiryLocal code (Fn.__do_global_dtors_aux.b0 π) ∧ Guarded (Fn.__do_global_dtors_aux.b0 π) := by
  exact ⟨by local_instructions Fn.__do_global_dtors_aux.b0, by guarded_ops Fn.__do_global_dtors_aux.b0⟩

private theorem block1 (π : Placement) : ExpiryLocal code (Fn.__do_global_dtors_aux.b1 π) ∧ Guarded (Fn.__do_global_dtors_aux.b1 π) := by
  exact ⟨by local_instructions Fn.__do_global_dtors_aux.b1, by guarded_ops Fn.__do_global_dtors_aux.b1⟩

private theorem block2 (π : Placement) : ExpiryLocal code (Fn.__do_global_dtors_aux.b2 π) ∧ Guarded (Fn.__do_global_dtors_aux.b2 π) := by
  exact ⟨by local_instructions Fn.__do_global_dtors_aux.b2, by guarded_ops Fn.__do_global_dtors_aux.b2⟩

private theorem block3 (π : Placement) : ExpiryLocal code (Fn.__do_global_dtors_aux.b3 π) ∧ Guarded (Fn.__do_global_dtors_aux.b3 π) := by
  exact ⟨by local_instructions Fn.__do_global_dtors_aux.b3, by guarded_ops Fn.__do_global_dtors_aux.b3⟩

private theorem block4 (π : Placement) : ExpiryLocal code (Fn.__do_global_dtors_aux.b4 π) ∧ Guarded (Fn.__do_global_dtors_aux.b4 π) := by
  exact ⟨by local_instructions Fn.__do_global_dtors_aux.b4, by guarded_ops Fn.__do_global_dtors_aux.b4⟩

private theorem block5 (π : Placement) : ExpiryLocal code (Fn.__do_global_dtors_aux.b5 π) ∧ Guarded (Fn.__do_global_dtors_aux.b5 π) := by
  exact ⟨by local_instructions Fn.__do_global_dtors_aux.b5, by guarded_ops Fn.__do_global_dtors_aux.b5⟩

theorem destructor : CheckedFunction count "__do_global_dtors_aux" := by
  have entry : image.entry "__do_global_dtors_aux" = some ⟨Fn.__do_global_dtors_aux.fn,place___do_global_dtors_aux⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__do_global_dtors_aux.fn,place___do_global_dtors_aux⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="__do_global_dtors_aux")) rfl
  apply checkFunction (limit:=14) entry
  · intro b body found
    have listed : ([Fn.__do_global_dtors_aux.b0 place___do_global_dtors_aux, Fn.__do_global_dtors_aux.b1 place___do_global_dtors_aux, Fn.__do_global_dtors_aux.b2 place___do_global_dtors_aux, Fn.__do_global_dtors_aux.b3 place___do_global_dtors_aux, Fn.__do_global_dtors_aux.b4 place___do_global_dtors_aux, Fn.__do_global_dtors_aux.b5 place___do_global_dtors_aux] : List (Body KernelData))[b]? = some body := by
      rw [← Table.get?_ofList]
      exact found
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp listed
    change b < 6 at lt
    rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · change some (Fn.__do_global_dtors_aux.b0 place___do_global_dtors_aux) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block0 _⟩
    · change some (Fn.__do_global_dtors_aux.b1 place___do_global_dtors_aux) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block1 _⟩
    · change some (Fn.__do_global_dtors_aux.b2 place___do_global_dtors_aux) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block2 _⟩
    · change some (Fn.__do_global_dtors_aux.b3 place___do_global_dtors_aux) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block3 _⟩
    · change some (Fn.__do_global_dtors_aux.b4 place___do_global_dtors_aux) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block4 _⟩
    · change some (Fn.__do_global_dtors_aux.b5 place___do_global_dtors_aux) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block5 _⟩
  · delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
    simp only [←Array.findSome?_toList]
    decide +kernel

end ProvableZdr.Llama2c.Main.Exit.FiniRegion
