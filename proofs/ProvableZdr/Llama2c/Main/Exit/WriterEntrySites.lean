import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.Main.Exit.WriterEntrySites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem entry : image.entry "__stdio_write" = some ⟨Fn.__stdio_write.fn,place___stdio_write⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_write.fn,place___stdio_write⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_write")) rfl

private noncomputable def block0 : CheckedSite := checkedSite (b:=0) entry
  (body:=Fn.__stdio_write.b0 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b0)
  (by guarded_ops Fn.__stdio_write.b0) (by shutdown_decoder)

private noncomputable def block1 : CheckedSite := checkedSite (b:=1) entry
  (body:=Fn.__stdio_write.b1 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b1)
  (by guarded_ops Fn.__stdio_write.b1) (by shutdown_decoder)

private noncomputable def block2 : CheckedSite := checkedSite (b:=2) entry
  (body:=Fn.__stdio_write.b2 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b2)
  (by guarded_ops Fn.__stdio_write.b2) (by shutdown_decoder)

private noncomputable def block3 : CheckedSite := checkedSite (b:=3) entry
  (body:=Fn.__stdio_write.b3 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b3)
  (by guarded_ops Fn.__stdio_write.b3) (by shutdown_decoder)

private noncomputable def block4 : CheckedSite := checkedSite (b:=4) entry
  (body:=Fn.__stdio_write.b4 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b4)
  (by guarded_ops Fn.__stdio_write.b4) (by shutdown_decoder)

private noncomputable def block10 : CheckedSite := checkedSite (b:=10) entry
  (body:=Fn.__stdio_write.b10 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b10)
  (by guarded_ops Fn.__stdio_write.b10) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [block0, block1, block2, block3, block4, block10]

end ProvableZdr.Llama2c.Main.Exit.WriterEntrySites
