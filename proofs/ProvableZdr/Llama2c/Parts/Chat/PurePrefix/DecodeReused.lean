import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeErrnoLocation
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeLibcFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeLibcMallocImpl
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeLock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMallocAllocMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMallocAllzerop
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMmap
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMprotect
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMunmap
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeSyscallRet
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeUnlock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeVmWait
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeAllocSlot
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeCalloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeGetMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMalloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMemcpy
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMemset
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeNontrivialFree
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.Lockfile
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.Unlockfile
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.StdioRead
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.StdioWrite
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.StdoutWrite
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.Toread
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.Memchr
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.SnWrite
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.StringRead

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode

theorem ct___errno_location : chatTable ⟨Fn.__errno_location.fn, place___errno_location⟩ = true :=
  chatTable_of_observeTable decodeErrnoLocation
theorem ct___libc_free : chatTable ⟨Fn.__libc_free.fn, place___libc_free⟩ = true :=
  chatTable_of_observeTable decodeLibcFree
theorem ct___libc_malloc_impl : chatTable ⟨Fn.__libc_malloc_impl.fn, place___libc_malloc_impl⟩ = true :=
  chatTable_of_observeTable decodeLibcMallocImpl
theorem ct___lock : chatTable ⟨Fn.__lock.fn, place___lock⟩ = true :=
  chatTable_of_observeTable decodeLock
theorem ct___malloc_alloc_meta : chatTable ⟨Fn.__malloc_alloc_meta.fn, place___malloc_alloc_meta⟩ = true :=
  chatTable_of_observeTable decodeMallocAllocMeta
theorem ct___malloc_allzerop : chatTable ⟨Fn.__malloc_allzerop.fn, place___malloc_allzerop⟩ = true :=
  chatTable_of_observeTable decodeMallocAllzerop
theorem ct___mmap : chatTable ⟨Fn.__mmap.fn, place___mmap⟩ = true :=
  chatTable_of_observeTable decodeMmap
theorem ct___mprotect : chatTable ⟨Fn.__mprotect.fn, place___mprotect⟩ = true :=
  chatTable_of_observeTable decodeMprotect
theorem ct___munmap : chatTable ⟨Fn.__munmap.fn, place___munmap⟩ = true :=
  chatTable_of_observeTable decodeMunmap
theorem ct___syscall_ret : chatTable ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩ = true :=
  chatTable_of_observeTable decodeSyscallRet
theorem ct___unlock : chatTable ⟨Fn.__unlock.fn, place___unlock⟩ = true :=
  chatTable_of_observeTable decodeUnlock
theorem ct___vm_wait : chatTable ⟨Fn.__vm_wait.fn, place___vm_wait⟩ = true :=
  chatTable_of_observeTable decodeVmWait
theorem ct_alloc_slot : chatTable ⟨Fn.alloc_slot.fn, place_alloc_slot⟩ = true :=
  chatTable_of_observeTable decodeAllocSlot
theorem ct_calloc : chatTable ⟨Fn.calloc.fn, place_calloc⟩ = true :=
  chatTable_of_observeTable decodeCalloc
theorem ct_free : chatTable ⟨Fn.free.fn, place_free⟩ = true :=
  chatTable_of_observeTable decodeFree
theorem ct_get_meta : chatTable ⟨Fn.get_meta.fn, place_get_meta⟩ = true :=
  chatTable_of_observeTable decodeGetMeta
theorem ct_malloc : chatTable ⟨Fn.malloc.fn, place_malloc⟩ = true :=
  chatTable_of_observeTable decodeMalloc
theorem ct_memcpy : chatTable ⟨Fn.memcpy.fn, place_memcpy⟩ = true :=
  chatTable_of_observeTable decodeMemcpy
theorem ct_memset : chatTable ⟨Fn.memset.fn, place_memset⟩ = true :=
  chatTable_of_observeTable decodeMemset
theorem ct_nontrivial_free : chatTable ⟨Fn.nontrivial_free.fn, place_nontrivial_free⟩ = true :=
  chatTable_of_observeTable decodeNontrivialFree
theorem ct___lockfile : chatTable ⟨Fn.__lockfile.fn, place___lockfile⟩ = true :=
  chatTable_of_freadTable decodeLockfile
theorem ct___unlockfile : chatTable ⟨Fn.__unlockfile.fn, place___unlockfile⟩ = true :=
  chatTable_of_freadTable decodeUnlockfile
theorem ct___stdio_read : chatTable ⟨Fn.__stdio_read.fn, place___stdio_read⟩ = true :=
  chatTable_of_freadTable decodeStdioRead
theorem ct___stdio_write : chatTable ⟨Fn.__stdio_write.fn, place___stdio_write⟩ = true :=
  chatTable_of_freadTable decodeStdioWrite
theorem ct___stdout_write : chatTable ⟨Fn.__stdout_write.fn, place___stdout_write⟩ = true :=
  chatTable_of_freadTable decodeStdoutWrite
theorem ct___toread : chatTable ⟨Fn.__toread.fn, place___toread⟩ = true :=
  chatTable_of_freadTable decodeToread
theorem ct_memchr : chatTable ⟨Fn.memchr.fn, place_memchr⟩ = true :=
  chatTable_of_freadTable decodeMemchr
theorem ct_sn_write : chatTable ⟨Fn.sn_write.fn, place_sn_write⟩ = true :=
  chatTable_of_freadTable decodeSnWrite
theorem ct_string_read : chatTable ⟨Fn.string_read.fn, place_string_read⟩ = true :=
  chatTable_of_freadTable decodeStringRead
theorem ct___lseek : chatTable ⟨Fn.__lseek.fn, place___lseek⟩ = true :=
  chatTable_of_observeTable (ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve.checkedOf
    (f := "__lseek") (by decide) rfl (by decide)).1
theorem ct___stdio_seek : chatTable ⟨Fn.__stdio_seek.fn, place___stdio_seek⟩ = true :=
  chatTable_of_observeTable (ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve.checkedOf
    (f := "__stdio_seek") (by decide) rfl (by decide)).1
theorem ct_strcmp : chatTable ⟨Fn.strcmp.fn, place_strcmp⟩ = true :=
  chatTable_of_formsTable ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.strcmpTable

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
