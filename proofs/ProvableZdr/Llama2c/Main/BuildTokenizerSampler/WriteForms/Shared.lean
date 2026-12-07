import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Registered

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

certify_file_blocks __errno_location 1 as errno
certify_file_blocks __lock 20 as lock
certify_file_blocks __unlock 9 as unlock
certify_file_blocks __vm_wait 1 as vmWait
certify_file_blocks __syscall_ret 4 as syscallRet
certify_file_blocks __munmap 5 as munmap

open X86Proofs.VM LinuxUser Img

def sharedSymbols : List Sym :=
  ["__errno_location", "__lock", "__unlock", "__vm_wait", "__syscall_ret", "__munmap"]

theorem sharedWrites {f : Sym} (known : f ∈ sharedSymbols) : SymbolWrites f := by
  intro e lookup
  simp only [sharedSymbols,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl
  · registered_write lookup "__errno_location" Fn.__errno_location.fn place___errno_location errno
  · registered_write lookup "__lock" Fn.__lock.fn place___lock lock
  · registered_write lookup "__unlock" Fn.__unlock.fn place___unlock unlock
  · registered_write lookup "__vm_wait" Fn.__vm_wait.fn place___vm_wait vmWait
  · registered_write lookup "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret syscallRet
  · registered_write lookup "__munmap" Fn.__munmap.fn place___munmap munmap

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
