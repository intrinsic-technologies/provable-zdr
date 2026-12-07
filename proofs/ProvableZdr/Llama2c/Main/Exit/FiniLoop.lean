import ProvableZdr.Llama2c.Main.Exit.FiniNames

namespace ProvableZdr.Llama2c.Main.Exit.FiniRegion

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

private theorem block0 (π : Placement) : ExpiryLocal code (Fn.__libc_exit_fini.b0 π) ∧ Guarded (Fn.__libc_exit_fini.b0 π) := by
  exact ⟨by local_instructions Fn.__libc_exit_fini.b0, by guarded_ops Fn.__libc_exit_fini.b0⟩

private theorem block1 (π : Placement) : ExpiryLocal code (Fn.__libc_exit_fini.b1 π) ∧ Guarded (Fn.__libc_exit_fini.b1 π) := by
  refine ⟨?_,by guarded_ops Fn.__libc_exit_fini.b1⟩
  unfold Fn.__libc_exit_fini.b1
  repeat' (apply expiryLocal_cons
           · intro args k file timer deadline time
             first
             | (solve | check_expiry_op)
             | (apply Mallocng.ScratchDepth.Interior.exec_local
                · intro s pc
                  apply and_congr
                  · simp (disch := exact pc) only [forAllInputs_dataCallMemPre]
                    rfl
                  · rfl
                · intro s; rfl))
  trivial

private theorem block2 (π : Placement) : ExpiryLocal code (Fn.__libc_exit_fini.b2 π) ∧ Guarded (Fn.__libc_exit_fini.b2 π) := by
  exact ⟨by local_instructions Fn.__libc_exit_fini.b2, by guarded_ops Fn.__libc_exit_fini.b2⟩

private theorem block3 (π : Placement) : ExpiryLocal code (Fn.__libc_exit_fini.b3 π) ∧ Guarded (Fn.__libc_exit_fini.b3 π) := by
  exact ⟨by local_instructions Fn.__libc_exit_fini.b3, by guarded_ops Fn.__libc_exit_fini.b3⟩

theorem finiLoop : CheckedFunction count "__libc_exit_fini" := by
  have entry : image.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn,place___libc_exit_fini⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__libc_exit_fini.fn,place___libc_exit_fini⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="__libc_exit_fini")) rfl
  apply checkFunction (limit:=16) entry
  · intro b body found
    have listed : ([Fn.__libc_exit_fini.b0 place___libc_exit_fini, Fn.__libc_exit_fini.b1 place___libc_exit_fini, Fn.__libc_exit_fini.b2 place___libc_exit_fini, Fn.__libc_exit_fini.b3 place___libc_exit_fini] : List (Body KernelData))[b]? = some body := by
      rw [← Table.get?_ofList]
      exact found
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp listed
    change b < 4 at lt
    rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl | rfl | rfl | rfl
    · change some (Fn.__libc_exit_fini.b0 place___libc_exit_fini) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block0 _⟩
    · change some (Fn.__libc_exit_fini.b1 place___libc_exit_fini) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block1 _⟩
    · change some (Fn.__libc_exit_fini.b2 place___libc_exit_fini) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block2 _⟩
    · change some (Fn.__libc_exit_fini.b3 place___libc_exit_fini) = some body at found
      cases found
      exact ⟨by decide,by decide,rfl,block3 _⟩
  · delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
    simp only [←Array.findSome?_toList]
    decide +kernel

end ProvableZdr.Llama2c.Main.Exit.FiniRegion
