import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.Main.Exit.ListSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem stdioEntry : image.entry "__stdio_exit" = some ⟨Fn.__stdio_exit.fn,place___stdio_exit⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_exit.fn,place___stdio_exit⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_exit")) rfl

private noncomputable def stdio0 : CheckedSite := checkedSite (b:=0) stdioEntry
  (body:=Fn.__stdio_exit.b0 place___stdio_exit) rfl (by local_instructions Fn.__stdio_exit.b0)
  (by guarded_ops Fn.__stdio_exit.b0) (by shutdown_decoder)

private noncomputable def stdio1 : CheckedSite := checkedSite (b:=1) stdioEntry
  (body:=Fn.__stdio_exit.b1 place___stdio_exit) rfl (by local_instructions Fn.__stdio_exit.b1)
  (by guarded_ops Fn.__stdio_exit.b1) (by shutdown_decoder)

private noncomputable def stdio4 : CheckedSite := checkedSite (b:=4) stdioEntry
  (body:=Fn.__stdio_exit.b4 place___stdio_exit) rfl (by local_instructions Fn.__stdio_exit.b4)
  (by guarded_ops Fn.__stdio_exit.b4) (by shutdown_decoder)

private noncomputable def stdio5 : CheckedSite := checkedSite (b:=5) stdioEntry
  (body:=Fn.__stdio_exit.b5 place___stdio_exit) rfl (by local_instructions Fn.__stdio_exit.b5)
  (by guarded_ops Fn.__stdio_exit.b5) (by shutdown_decoder)

private theorem listLockEntry : image.entry "__ofl_lock" = some ⟨Fn.__ofl_lock.fn,place___ofl_lock⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__ofl_lock.fn,place___ofl_lock⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__ofl_lock")) rfl

private noncomputable def listLock0 : CheckedSite := checkedSite (b:=0) listLockEntry
  (body:=Fn.__ofl_lock.b0 place___ofl_lock) rfl (by local_instructions Fn.__ofl_lock.b0)
  (by guarded_ops Fn.__ofl_lock.b0) (by shutdown_decoder)

private noncomputable def listLock1 : CheckedSite := checkedSite (b:=1) listLockEntry
  (body:=Fn.__ofl_lock.b1 place___ofl_lock) rfl (by local_instructions Fn.__ofl_lock.b1)
  (by guarded_ops Fn.__ofl_lock.b1) (by shutdown_decoder)

private theorem lockEntry : image.entry "__lock" = some ⟨Fn.__lock.fn,place___lock⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__lock.fn,place___lock⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__lock")) rfl

private noncomputable def lock0 : CheckedSite := checkedSite (b:=0) lockEntry
  (body:=Fn.__lock.b0 place___lock) rfl (by local_instructions Fn.__lock.b0)
  (by guarded_ops Fn.__lock.b0) (by shutdown_decoder)

private noncomputable def lock3 : CheckedSite := checkedSite (b:=3) lockEntry
  (body:=Fn.__lock.b3 place___lock) rfl (by local_instructions Fn.__lock.b3)
  (by guarded_ops Fn.__lock.b3) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [stdio0, stdio1, stdio4, stdio5, listLock0, listLock1, lock0, lock3]

end ProvableZdr.Llama2c.Main.Exit.ListSites
