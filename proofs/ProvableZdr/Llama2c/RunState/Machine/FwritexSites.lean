import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.RunState.Machine.FwritexSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem entry : image.entry "__fwritex" = some ⟨Fn.__fwritex.fn,place___fwritex⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__fwritex.fn,place___fwritex⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__fwritex")) rfl

noncomputable def block0 : CheckedSite := checkedSite (b:=0) entry
  (body:=Fn.__fwritex.b0 place___fwritex) rfl (by local_instructions Fn.__fwritex.b0)
  (by guarded_ops Fn.__fwritex.b0) (by shutdown_decoder)

noncomputable def block1 : CheckedSite := checkedSite (b:=1) entry
  (body:=Fn.__fwritex.b1 place___fwritex) rfl (by local_instructions Fn.__fwritex.b1)
  (by guarded_ops Fn.__fwritex.b1) (by shutdown_decoder)

noncomputable def block7 : CheckedSite := checkedSite (b:=7) entry
  (body:=Fn.__fwritex.b7 place___fwritex) rfl (by local_instructions Fn.__fwritex.b7)
  (by guarded_ops Fn.__fwritex.b7) (by shutdown_decoder)

noncomputable def block8 : CheckedSite := checkedSite (b:=8) entry
  (body:=Fn.__fwritex.b8 place___fwritex) rfl (by local_instructions Fn.__fwritex.b8)
  (by guarded_ops Fn.__fwritex.b8) (by shutdown_decoder)

noncomputable def block9 : CheckedSite := checkedSite (b:=9) entry
  (body:=Fn.__fwritex.b9 place___fwritex) rfl (by local_instructions Fn.__fwritex.b9)
  (by guarded_ops Fn.__fwritex.b9) (by shutdown_decoder)

noncomputable def block10 : CheckedSite := checkedSite (b:=10) entry
  (body:=Fn.__fwritex.b10 place___fwritex) rfl (by local_instructions Fn.__fwritex.b10)
  (by guarded_ops Fn.__fwritex.b10) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [block0, block1, block7, block8, block9, block10]

end ProvableZdr.Llama2c.RunState.Machine.FwritexSites
