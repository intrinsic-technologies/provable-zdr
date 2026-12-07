import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.RunState.Machine.FwriteSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem entry : image.entry "fwrite" = some ⟨Fn.fwrite.fn,place_fwrite⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.fwrite.fn,place_fwrite⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="fwrite")) rfl

noncomputable def block0 : CheckedSite := checkedSite (b:=0) entry
  (body:=Fn.fwrite.b0 place_fwrite) rfl (by local_instructions Fn.fwrite.b0)
  (by guarded_ops Fn.fwrite.b0) (by shutdown_decoder)

noncomputable def block1 : CheckedSite := checkedSite (b:=1) entry
  (body:=Fn.fwrite.b1 place_fwrite) rfl (by local_instructions Fn.fwrite.b1)
  (by guarded_ops Fn.fwrite.b1) (by shutdown_decoder)

noncomputable def block2 : CheckedSite := checkedSite (b:=2) entry
  (body:=Fn.fwrite.b2 place_fwrite) rfl (by local_instructions Fn.fwrite.b2)
  (by guarded_ops Fn.fwrite.b2) (by shutdown_decoder)

noncomputable def block3 : CheckedSite := checkedSite (b:=3) entry
  (body:=Fn.fwrite.b3 place_fwrite) rfl (by local_instructions Fn.fwrite.b3)
  (by guarded_ops Fn.fwrite.b3) (by shutdown_decoder)

noncomputable def block4 : CheckedSite := checkedSite (b:=4) entry
  (body:=Fn.fwrite.b4 place_fwrite) rfl (by local_instructions Fn.fwrite.b4)
  (by guarded_ops Fn.fwrite.b4) (by shutdown_decoder)

noncomputable def block5 : CheckedSite := checkedSite (b:=5) entry
  (body:=Fn.fwrite.b5 place_fwrite) rfl (by local_instructions Fn.fwrite.b5)
  (by guarded_ops Fn.fwrite.b5) (by shutdown_decoder)

noncomputable def block6 : CheckedSite := checkedSite (b:=6) entry
  (body:=Fn.fwrite.b6 place_fwrite) rfl (by local_instructions Fn.fwrite.b6)
  (by guarded_ops Fn.fwrite.b6) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [block0, block1, block2, block3, block4, block5, block6]

end ProvableZdr.Llama2c.RunState.Machine.FwriteSites
