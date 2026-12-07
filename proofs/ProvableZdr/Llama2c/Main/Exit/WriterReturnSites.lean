import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.Main.Exit.WriterReturnSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem entry : image.entry "__stdio_write" = some ⟨Fn.__stdio_write.fn,place___stdio_write⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_write.fn,place___stdio_write⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_write")) rfl

private noncomputable def block5 : CheckedSite := checkedSite (b:=5) entry
  (body:=Fn.__stdio_write.b5 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b5)
  (by guarded_ops Fn.__stdio_write.b5) (by shutdown_decoder)

private noncomputable def block6 : CheckedSite := checkedSite (b:=6) entry
  (body:=Fn.__stdio_write.b6 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b6)
  (by guarded_ops Fn.__stdio_write.b6) (by shutdown_decoder)

private noncomputable def block7 : CheckedSite := checkedSite (b:=7) entry
  (body:=Fn.__stdio_write.b7 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b7)
  (by guarded_ops Fn.__stdio_write.b7) (by shutdown_decoder)

private noncomputable def block8 : CheckedSite := checkedSite (b:=8) entry
  (body:=Fn.__stdio_write.b8 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b8)
  (by guarded_ops Fn.__stdio_write.b8) (by shutdown_decoder)

private noncomputable def block12 : CheckedSite := checkedSite (b:=12) entry
  (body:=Fn.__stdio_write.b12 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b12)
  (by guarded_ops Fn.__stdio_write.b12) (by shutdown_decoder)

private noncomputable def block13 : CheckedSite := checkedSite (b:=13) entry
  (body:=Fn.__stdio_write.b13 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b13)
  (by guarded_ops Fn.__stdio_write.b13) (by shutdown_decoder)

private noncomputable def block14 : CheckedSite := checkedSite (b:=14) entry
  (body:=Fn.__stdio_write.b14 place___stdio_write) rfl (by local_instructions Fn.__stdio_write.b14)
  (by guarded_ops Fn.__stdio_write.b14) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [block5, block6, block7, block8, block12, block13, block14]

end ProvableZdr.Llama2c.Main.Exit.WriterReturnSites
