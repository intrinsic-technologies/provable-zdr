import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.Main.Exit.WriterProbeSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem entry : image.entry "__stdout_write" = some ⟨Fn.__stdout_write.fn,place___stdout_write⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdout_write.fn,place___stdout_write⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdout_write")) rfl

private noncomputable def block0 : CheckedSite := checkedSite (b:=0) entry
  (body:=Fn.__stdout_write.b0 place___stdout_write) rfl (by local_instructions Fn.__stdout_write.b0)
  (by guarded_ops Fn.__stdout_write.b0) (by shutdown_decoder)

private noncomputable def block1 : CheckedSite := checkedSite (b:=1) entry
  (body:=Fn.__stdout_write.b1 place___stdout_write) rfl (by local_instructions Fn.__stdout_write.b1)
  (by guarded_ops Fn.__stdout_write.b1) (by shutdown_decoder)

private noncomputable def block3 : CheckedSite := checkedSite (b:=3) entry
  (body:=Fn.__stdout_write.b3 place___stdout_write) rfl (by local_instructions Fn.__stdout_write.b3)
  (by guarded_ops Fn.__stdout_write.b3) (by shutdown_decoder)

private noncomputable def block4 : CheckedSite := checkedSite (b:=4) entry
  (body:=Fn.__stdout_write.b4 place___stdout_write) rfl (by local_instructions Fn.__stdout_write.b4)
  (by guarded_ops Fn.__stdout_write.b4) (by shutdown_decoder)

private noncomputable def block5 : CheckedSite := checkedSite (b:=5) entry
  (body:=Fn.__stdout_write.b5 place___stdout_write) rfl (by local_instructions Fn.__stdout_write.b5)
  (by guarded_ops Fn.__stdout_write.b5) (by shutdown_decoder)

private noncomputable def block6 : CheckedSite := checkedSite (b:=6) entry
  (body:=Fn.__stdout_write.b6 place___stdout_write) rfl (by local_instructions Fn.__stdout_write.b6)
  (by guarded_ops Fn.__stdout_write.b6) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [block0, block1, block3, block4, block5, block6]

end ProvableZdr.Llama2c.Main.Exit.WriterProbeSites
