import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.RunState.Machine.TowriteSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem entry : image.entry "__towrite" = some ⟨Fn.__towrite.fn,place___towrite⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__towrite.fn,place___towrite⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__towrite")) rfl

noncomputable def block0 : CheckedSite := checkedSite (b:=0) entry
  (body:=Fn.__towrite.b0 place___towrite) rfl (by local_instructions Fn.__towrite.b0)
  (by guarded_ops Fn.__towrite.b0) (by shutdown_decoder)

noncomputable def block1 : CheckedSite := checkedSite (b:=1) entry
  (body:=Fn.__towrite.b1 place___towrite) rfl (by local_instructions Fn.__towrite.b1)
  (by guarded_ops Fn.__towrite.b1) (by shutdown_decoder)

noncomputable def block2 : CheckedSite := checkedSite (b:=2) entry
  (body:=Fn.__towrite.b2 place___towrite) rfl (by local_instructions Fn.__towrite.b2)
  (by guarded_ops Fn.__towrite.b2) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [block0, block1, block2]

end ProvableZdr.Llama2c.RunState.Machine.TowriteSites
