import ProvableZdr.Llama2c.Main.Exit.BlockList

namespace ProvableZdr.Llama2c.Main.Exit.CloseSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem closeEntry : image.entry "close_file" = some ⟨Fn.close_file.fn,place_close_file⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.close_file.fn,place_close_file⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="close_file")) rfl

private noncomputable def close0 : CheckedSite := checkedSite (b:=0) closeEntry
  (body:=Fn.close_file.b0 place_close_file) rfl (by local_instructions Fn.close_file.b0)
  (by guarded_ops Fn.close_file.b0) (by shutdown_decoder)

private noncomputable def close1 : CheckedSite := checkedSite (b:=1) closeEntry
  (body:=Fn.close_file.b1 place_close_file) rfl (by local_instructions Fn.close_file.b1)
  (by guarded_ops Fn.close_file.b1) (by shutdown_decoder)

private noncomputable def close2 : CheckedSite := checkedSite (b:=2) closeEntry
  (body:=Fn.close_file.b2 place_close_file) rfl (by local_instructions Fn.close_file.b2)
  (by guarded_ops Fn.close_file.b2) (by shutdown_decoder)

private noncomputable def close4 : CheckedSite := checkedSite (b:=4) closeEntry
  (body:=Fn.close_file.b4 place_close_file) rfl (by local_instructions Fn.close_file.b4)
  (by guarded_ops Fn.close_file.b4) (by shutdown_decoder)

private noncomputable def close5 : CheckedSite := checkedSite (b:=5) closeEntry
  (body:=Fn.close_file.b5 place_close_file) rfl (by local_instructions Fn.close_file.b5)
  (by guarded_ops Fn.close_file.b5) (by shutdown_decoder)

private noncomputable def close8 : CheckedSite := checkedSite (b:=8) closeEntry
  (body:=Fn.close_file.b8 place_close_file) rfl (by local_instructions Fn.close_file.b8)
  (by guarded_ops Fn.close_file.b8) (by shutdown_decoder)

private noncomputable def close9 : CheckedSite := checkedSite (b:=9) closeEntry
  (body:=Fn.close_file.b9 place_close_file) rfl (by local_instructions Fn.close_file.b9)
  (by guarded_ops Fn.close_file.b9) (by shutdown_decoder)

private theorem stdioEntry : image.entry "__stdio_exit" = some ⟨Fn.__stdio_exit.fn,place___stdio_exit⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_exit.fn,place___stdio_exit⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_exit")) rfl

private noncomputable def stdio6 : CheckedSite := checkedSite (b:=6) stdioEntry
  (body:=Fn.__stdio_exit.b6 place___stdio_exit) rfl (by local_instructions Fn.__stdio_exit.b6)
  (by guarded_ops Fn.__stdio_exit.b6) (by shutdown_decoder)

private noncomputable def stdio7 : CheckedSite := checkedSite (b:=7) stdioEntry
  (body:=Fn.__stdio_exit.b7 place___stdio_exit) rfl (by local_instructions Fn.__stdio_exit.b7)
  (by guarded_ops Fn.__stdio_exit.b7) (by shutdown_decoder)

private theorem seekEntry : image.entry "__lseek" = some ⟨Fn.__lseek.fn,place___lseek⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__lseek.fn,place___lseek⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__lseek")) rfl

private noncomputable def seek0 : CheckedSite := checkedSite (b:=0) seekEntry
  (body:=Fn.__lseek.b0 place___lseek) rfl (by local_instructions Fn.__lseek.b0)
  (by guarded_ops Fn.__lseek.b0) (by shutdown_decoder)

private noncomputable def seek2 : CheckedSite := checkedSite (b:=2) seekEntry
  (body:=Fn.__lseek.b2 place___lseek) rfl (by local_instructions Fn.__lseek.b2)
  (by guarded_ops Fn.__lseek.b2) (by shutdown_decoder)

private theorem stdioSeekEntry : image.entry "__stdio_seek" = some ⟨Fn.__stdio_seek.fn,place___stdio_seek⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_seek.fn,place___stdio_seek⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_seek")) rfl

private noncomputable def stdioSeek0 : CheckedSite := checkedSite (b:=0) stdioSeekEntry
  (body:=Fn.__stdio_seek.b0 place___stdio_seek) rfl (by local_instructions Fn.__stdio_seek.b0)
  (by guarded_ops Fn.__stdio_seek.b0) (by shutdown_decoder)

private theorem normalizeEntry : image.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn,place___syscall_ret⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__syscall_ret.fn,place___syscall_ret⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__syscall_ret")) rfl

private noncomputable def normalize0 : CheckedSite := checkedSite (b:=0) normalizeEntry
  (body:=Fn.__syscall_ret.b0 place___syscall_ret) rfl (by local_instructions Fn.__syscall_ret.b0)
  (by guarded_ops Fn.__syscall_ret.b0) (by shutdown_decoder)

private noncomputable def normalize1 : CheckedSite := checkedSite (b:=1) normalizeEntry
  (body:=Fn.__syscall_ret.b1 place___syscall_ret) rfl (by local_instructions Fn.__syscall_ret.b1)
  (by guarded_ops Fn.__syscall_ret.b1) (by shutdown_decoder)

private noncomputable def normalize2 : CheckedSite := checkedSite (b:=2) normalizeEntry
  (body:=Fn.__syscall_ret.b2 place___syscall_ret) rfl (by local_instructions Fn.__syscall_ret.b2)
  (by guarded_ops Fn.__syscall_ret.b2) (by shutdown_decoder)

private noncomputable def normalize3 : CheckedSite := checkedSite (b:=3) normalizeEntry
  (body:=Fn.__syscall_ret.b3 place___syscall_ret) rfl (by local_instructions Fn.__syscall_ret.b3)
  (by guarded_ops Fn.__syscall_ret.b3) (by shutdown_decoder)

private theorem errnoEntry : image.entry "__errno_location" = some ⟨Fn.__errno_location.fn,place___errno_location⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__errno_location.fn,place___errno_location⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__errno_location")) rfl

private noncomputable def errno0 : CheckedSite := checkedSite (b:=0) errnoEntry
  (body:=Fn.__errno_location.b0 place___errno_location) rfl (by local_instructions Fn.__errno_location.b0)
  (by guarded_ops Fn.__errno_location.b0) (by shutdown_decoder)

noncomputable def sites : List CheckedSite := [close0, close1, close2, close4, close5, close8, close9, stdio6, stdio7, seek0, seek2, stdioSeek0, normalize0, normalize1, normalize2, normalize3, errno0]

end ProvableZdr.Llama2c.Main.Exit.CloseSites
