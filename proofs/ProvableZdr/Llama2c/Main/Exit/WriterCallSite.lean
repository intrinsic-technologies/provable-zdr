import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.Main.Exit.WriterCallSite

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem entry : image.entry "close_file" = some ⟨Fn.close_file.fn,place_close_file⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.close_file.fn,place_close_file⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="close_file")) rfl

private theorem localCall (π : Placement) : ExpiryLocal code (Fn.close_file.b3 π) := by
  unfold Fn.close_file.b3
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

private noncomputable def block3 : CheckedSite := checkedSite (b:=3) entry
  (body:=Fn.close_file.b3 place_close_file) rfl (localCall _)
  (by guarded_ops Fn.close_file.b3) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [block3]

end ProvableZdr.Llama2c.Main.Exit.WriterCallSite
