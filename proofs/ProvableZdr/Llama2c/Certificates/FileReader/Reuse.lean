import ProvableZdr.Llama2c.Certificates.FileReader.Closure
import ProvableZdr.Llama2c.Certificates.FileReader.Restrict
import ProvableZdr.Mallocng.ScratchDepth.Interior.ImageLayout
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lockfile
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lseek
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.OflLock
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.OflUnlock
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioRead
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioSeek
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioWrite
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdoutWrite
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Toread
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Unlockfile
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fflush
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Memchr
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.SnWrite
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StringRead
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strlen

/-! Reuse of existing allocator (18 functions, 475 blocks) and `chat` (15 functions,
    165 blocks) registrations inside the file-reader union closure (`fileClosureNames`),
    lifted directly into `ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor fileDepth fileMaxDepth fileMember`
    via `CallsClosed` restriction without regenerating any block tables or locality proofs.
-/

namespace ProvableZdr.Llama2c.Certificates.FileReader.Reuse

open X86Proofs.VM
open LinuxUser
open ProvableZdr.Llama2c.Img (image code instrs namesNodup entries)
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure
open ProvableZdr.Llama2c.Certificates.FileReader.Closure
open ProvableZdr.Llama2c.Certificates.FileReader.Restrict

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-- The 18 allocator functions in `fileClosureNames` reused from `ImageLayout.allocatorRegistered`. -/
def fileAllocatorNames : List Sym := [
  "__errno_location",
  "__libc_free",
  "__libc_malloc_impl",
  "__lock",
  "__malloc_alloc_meta",
  "__mmap",
  "__mprotect",
  "__munmap",
  "__syscall_ret",
  "__unlock",
  "__vm_wait",
  "alloc_slot",
  "free",
  "get_meta",
  "malloc",
  "memcpy",
  "memset",
  "nontrivial_free"
]

/-- The 15 `chat`-closure functions in `fileClosureNames` reused from `ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.*`. -/
def fileChatNames : List Sym := [
  "__lockfile",
  "__lseek",
  "__ofl_lock",
  "__ofl_unlock",
  "__stdio_read",
  "__stdio_seek",
  "__stdio_write",
  "__stdout_write",
  "__toread",
  "__unlockfile",
  "fflush",
  "memchr",
  "sn_write",
  "string_read",
  "strlen"
]

theorem fileAllocatorNames_length : fileAllocatorNames.length = 18 := rfl

theorem fileChatNames_length : fileChatNames.length = 15 := rfl

private def inFile (g : Sym) : Bool := decide (g ∈ fileClosureNames)

private theorem inFile_sound (g : Sym) (h : inFile g = true) : fileMember g :=
  of_decide_eq_true h

local macro "lift_alloc_file" sym:str fn:ident place:ident past:ident nb:num : tactic => `(tactic|
  (refine registeredFor_ofAllocatorRestrict (by decide)
     (fun k => (fileDepth_eq_allocatorDepth (by decide +kernel) (by decide +kernel) k).symm)
     (callsClosed_entry_of_check
       (e₀ := ⟨$fn, $place⟩)
       (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
         (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
       inFile_sound
       ($past $place)
       (by kernel_rfl : callsClosedCheck (Entry.func (⟨$fn, $place⟩ : Entry KernelData)) inFile $nb = true))
     (allocatorRegistered $sym (by decide +kernel))))

local macro "lift_chat_file" sym:str fn:ident place:ident past:ident nb:num reg:term : tactic => `(tactic|
  (refine registeredFor_ofChatRestrict (by decide)
     (fun k => (fileDepth_eq_chatDepth (by decide +kernel) (by decide +kernel) k).symm)
     (callsClosed_entry_of_check
       (e₀ := ⟨$fn, $place⟩)
       (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
         (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
       inFile_sound
       ($past $place)
       (by kernel_rfl : callsClosedCheck (Entry.func (⟨$fn, $place⟩ : Entry KernelData)) inFile $nb = true))
     $reg))

/-! ## Reused allocator registrations (18 functions, 475 blocks) -/

private theorem reg___errno_location : RegisteredFor fileDepth fileMaxDepth fileMember "__errno_location" := by
  lift_alloc_file "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1

private theorem reg___libc_free : RegisteredFor fileDepth fileMaxDepth fileMember "__libc_free" := by
  lift_alloc_file "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.blocks_past 39

private theorem reg___libc_malloc_impl : RegisteredFor fileDepth fileMaxDepth fileMember "__libc_malloc_impl" := by
  lift_alloc_file "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl Fn.__libc_malloc_impl.blocks_past 72

private theorem reg___lock : RegisteredFor fileDepth fileMaxDepth fileMember "__lock" := by
  lift_alloc_file "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past 20

private theorem reg___malloc_alloc_meta : RegisteredFor fileDepth fileMaxDepth fileMember "__malloc_alloc_meta" := by
  lift_alloc_file "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta Fn.__malloc_alloc_meta.blocks_past 47

private theorem reg___mmap : RegisteredFor fileDepth fileMaxDepth fileMember "__mmap" := by
  lift_alloc_file "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.blocks_past 16

private theorem reg___mprotect : RegisteredFor fileDepth fileMaxDepth fileMember "__mprotect" := by
  lift_alloc_file "__mprotect" Fn.__mprotect.fn place___mprotect Fn.__mprotect.blocks_past 4

private theorem reg___munmap : RegisteredFor fileDepth fileMaxDepth fileMember "__munmap" := by
  lift_alloc_file "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past 5

private theorem reg___syscall_ret : RegisteredFor fileDepth fileMaxDepth fileMember "__syscall_ret" := by
  lift_alloc_file "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4

private theorem reg___unlock : RegisteredFor fileDepth fileMaxDepth fileMember "__unlock" := by
  lift_alloc_file "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past 9

private theorem reg___vm_wait : RegisteredFor fileDepth fileMaxDepth fileMember "__vm_wait" := by
  lift_alloc_file "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past 1

private theorem reg_alloc_slot : RegisteredFor fileDepth fileMaxDepth fileMember "alloc_slot" := by
  lift_alloc_file "alloc_slot" Fn.alloc_slot.fn place_alloc_slot Fn.alloc_slot.blocks_past 137

private theorem reg_free : RegisteredFor fileDepth fileMaxDepth fileMember "free" := by
  lift_alloc_file "free" Fn.free.fn place_free Fn.free.blocks_past 1

private theorem reg_get_meta : RegisteredFor fileDepth fileMaxDepth fileMember "get_meta" := by
  lift_alloc_file "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.blocks_past 28

private theorem reg_malloc : RegisteredFor fileDepth fileMaxDepth fileMember "malloc" := by
  lift_alloc_file "malloc" Fn.malloc.fn place_malloc Fn.malloc.blocks_past 1

private theorem reg_memcpy : RegisteredFor fileDepth fileMaxDepth fileMember "memcpy" := by
  lift_alloc_file "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past 8

private theorem reg_memset : RegisteredFor fileDepth fileMaxDepth fileMember "memset" := by
  lift_alloc_file "memset" Fn.memset.fn place_memset Fn.memset.blocks_past 14

private theorem reg_nontrivial_free : RegisteredFor fileDepth fileMaxDepth fileMember "nontrivial_free" := by
  lift_alloc_file "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.blocks_past 68

/-- All 18 allocator functions in `fileClosureNames` have framework `RegisteredFor`
    evidence under `fileDepth`, `fileMaxDepth`, and `fileMember`. -/
theorem allocatorReused_registered :
    ∀ f ∈ fileAllocatorNames, RegisteredFor fileDepth fileMaxDepth fileMember f := by
  intro f hf
  simp only [fileAllocatorNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reg___errno_location
  · exact reg___libc_free
  · exact reg___libc_malloc_impl
  · exact reg___lock
  · exact reg___malloc_alloc_meta
  · exact reg___mmap
  · exact reg___mprotect
  · exact reg___munmap
  · exact reg___syscall_ret
  · exact reg___unlock
  · exact reg___vm_wait
  · exact reg_alloc_slot
  · exact reg_free
  · exact reg_get_meta
  · exact reg_malloc
  · exact reg_memcpy
  · exact reg_memset
  · exact reg_nontrivial_free

/-! ## Reused `chat`-closure registrations (15 functions, 165 blocks) -/

private theorem reg___lockfile : RegisteredFor fileDepth fileMaxDepth fileMember "__lockfile" := by
  lift_chat_file "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past 15
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lockfile.registered

private theorem reg___lseek : RegisteredFor fileDepth fileMaxDepth fileMember "__lseek" := by
  lift_chat_file "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past 3
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lseek.registered

private theorem reg___ofl_lock : RegisteredFor fileDepth fileMaxDepth fileMember "__ofl_lock" := by
  lift_chat_file "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past 2
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.OflLock.registered

private theorem reg___ofl_unlock : RegisteredFor fileDepth fileMaxDepth fileMember "__ofl_unlock" := by
  lift_chat_file "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past 1
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.OflUnlock.registered

private theorem reg___stdio_read : RegisteredFor fileDepth fileMaxDepth fileMember "__stdio_read" := by
  lift_chat_file "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.blocks_past 15
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioRead.registered

private theorem reg___stdio_seek : RegisteredFor fileDepth fileMaxDepth fileMember "__stdio_seek" := by
  lift_chat_file "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past 1
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioSeek.registered

private theorem reg___stdio_write : RegisteredFor fileDepth fileMaxDepth fileMember "__stdio_write" := by
  lift_chat_file "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past 17
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioWrite.registered

private theorem reg___stdout_write : RegisteredFor fileDepth fileMaxDepth fileMember "__stdout_write" := by
  lift_chat_file "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past 7
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdoutWrite.registered

private theorem reg___toread : RegisteredFor fileDepth fileMaxDepth fileMember "__toread" := by
  lift_chat_file "__toread" Fn.__toread.fn place___toread Fn.__toread.blocks_past 6
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Toread.registered

private theorem reg___unlockfile : RegisteredFor fileDepth fileMaxDepth fileMember "__unlockfile" := by
  lift_chat_file "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past 8
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Unlockfile.registered

private theorem reg_fflush : RegisteredFor fileDepth fileMaxDepth fileMember "fflush" := by
  lift_chat_file "fflush" Fn.fflush.fn place_fflush Fn.fflush.blocks_past 40
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fflush.registered

private theorem reg_memchr : RegisteredFor fileDepth fileMaxDepth fileMember "memchr" := by
  lift_chat_file "memchr" Fn.memchr.fn place_memchr Fn.memchr.blocks_past 24
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Memchr.registered

private theorem reg_sn_write : RegisteredFor fileDepth fileMaxDepth fileMember "sn_write" := by
  lift_chat_file "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past 8
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.SnWrite.registered

private theorem reg_string_read : RegisteredFor fileDepth fileMaxDepth fileMember "string_read" := by
  lift_chat_file "string_read" Fn.string_read.fn place_string_read Fn.string_read.blocks_past 6
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StringRead.registered

private theorem reg_strlen : RegisteredFor fileDepth fileMaxDepth fileMember "strlen" := by
  lift_chat_file "strlen" Fn.strlen.fn place_strlen Fn.strlen.blocks_past 12
    ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strlen.registered

/-- All 15 `chat`-closure functions in `fileClosureNames` have framework `RegisteredFor`
    evidence under `fileDepth`, `fileMaxDepth`, and `fileMember`. -/
theorem chatReused_registered :
    ∀ f ∈ fileChatNames, RegisteredFor fileDepth fileMaxDepth fileMember f := by
  intro f hf
  simp only [fileChatNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact reg___lockfile
  · exact reg___lseek
  · exact reg___ofl_lock
  · exact reg___ofl_unlock
  · exact reg___stdio_read
  · exact reg___stdio_seek
  · exact reg___stdio_write
  · exact reg___stdout_write
  · exact reg___toread
  · exact reg___unlockfile
  · exact reg_fflush
  · exact reg_memchr
  · exact reg_sn_write
  · exact reg_string_read
  · exact reg_strlen

end ProvableZdr.Llama2c.Certificates.FileReader.Reuse
