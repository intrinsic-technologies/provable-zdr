import ProvableZdr.Llama2c.Img.Frames0
import ProvableZdr.Llama2c.Img.Frames1
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorSymbols
import ProvableZdr.Llama2c.Certificates.ChatCode.Closure

/-! Static call-graph union closure of the file-reader library surface in the
    frozen linked image (`ProvableZdr.Llama2c.Img`).

## Roots (9 symbols)
Union of library functions reached by:
- checkpoint reader: `fread`, `fseek`, `ftell`, `fclose`
- reopen / mmap path: `open`, `close`, `__mmap`, `__munmap`
- tokenizer builder: `fopen` (`open`/`fcntl` syscalls inline, `__fdopen`, `malloc` of `FILE`), `fread`, `fclose`

## Summary
- **In-image reachable functions (`fileClosureNames`):** 52 functions, 832 blocks.
- **Non-image external targets:** 0 (completely closed in `ProvableZdr.Llama2c.Img`).
- **In-image function relocations escaping `fileClosureNames`:** 0.
- **Reuse breakdown (33 / 52 functions, 640 / 832 blocks reused without regeneration):**
  - **Already in `allocatorNames` (`ImageLayout.allocatorRegistered`):** 18 functions, 475 blocks
    (`__errno_location`, `__libc_free`, `__libc_malloc_impl`, `__lock`, `__malloc_alloc_meta`,
    `__mmap`, `__mprotect`, `__munmap`, `__syscall_ret`, `__unlock`, `__vm_wait`, `alloc_slot`,
    `free`, `get_meta`, `malloc`, `memcpy`, `memset`, `nontrivial_free`).
  - **Already in `ChatCode.Registered` (`ChatCode.Symbols.*`, 248-bounded `ChatRegistered`):** 15 functions, 165 blocks
    (`__lockfile`, `__lseek`, `__ofl_lock`, `__ofl_unlock`, `__stdio_read`, `__stdio_seek`,
    `__stdio_write`, `__stdout_write`, `__toread`, `__unlockfile`, `fflush`, `memchr`,
    `sn_write`, `string_read`, `strlen`).
  - **New registrations in `ProvableZdr.Llama2c.Certificates.FileReader`:** 19 functions, 192 blocks
    (17 of 19 reuse existing `ExpiryLocal` proofs from `CheckpointLocal*`; only `__fmodeflags`
    and `close` — 14 blocks total — add new `Locality` modules).
- **Superset of `CheckpointLibraryPC`:** includes all 38 / 38 functions of
  `ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC` plus the 14 tokenizer/`fopen`/`close` functions
  (`fopen`, `__fdopen`, `__fmodeflags`, `__ofl_add`, `strchr`, `__strchrnul`, `strlen`,
  `malloc`, `__libc_malloc_impl`, `__malloc_alloc_meta`, `__mprotect`, `alloc_slot`, `memset`, `close`).
- **Depth bound & anomalies:**
  - Maximum static stack depth across all 52 functions is **104** (attained by `__stdio_write`
    and `open`), well within **`fileMaxDepth := 248`**.
  - `__aio_close` (1 block: `mov eax, edi; ret`, depth 0) is re-exported from
    `LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close` and absent from `Frames0`/`Frames1`;
    `fileDepth "__aio_close"` falls through to `0`.
  - Across all 19 newly registered functions: 0 dead-RSP blocks, 0 `cutBlock`s, 0 traps,
    0 `switchBr`s, 6 `switchCall`s, and 4 `pushImm8`s.
- **Closure check:** Verified independently by `tools/check_file_closure.py` against
  `ProvableZdr/Llama2c/Img/Fn/*.lean` and `Frames0`/`Frames1`.

## Complete Census Table (52 functions, 832 blocks)

| # | Function | Blocks | MaxDepth | Callees (direct / tail / switch) | Shortest Path from Roots | Registration Source / Notes |
|---:|---|---:|---:|---|---|---|
| 1 | `__aio_close` | 1 | 0 (no frame table) | — | `close → __aio_close` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 2 | `__errno_location` | 1 | 0 | — | `fopen → __errno_location` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 3 | `__fdopen` | 32 | 40 | __errno_location, __ofl_add, malloc, memset, strchr, syscall×4 | `fopen → __fdopen` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*` |
| 4 | `__fmodeflags` | 10 | 24 | strchr | `fopen → __fmodeflags` | **File (new)**; new `Locality` |
| 5 | `__fseeko_unlocked` | 14 | 24 | __errno_location, __stdio_seek[swCall], __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall] | `fseek → __fseeko_unlocked` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 6 | `__ftello_unlocked` | 10 | 8 | __stdio_seek[swCall] | `ftell → __ftello_unlocked` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 7 | `__libc_free` | 39 | 40 | __errno_location, __lock, __munmap, __unlock, get_meta, nontrivial_free, trap×7 | `fclose → free → __libc_free` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 8 | `__libc_malloc_impl` | 72 | 72 | __errno_location, __lock, __malloc_alloc_meta, __mmap, __munmap, __unlock, alloc_slot, trap×2 | `fopen → __fdopen → malloc → __libc_malloc_impl` | allocator (`ImageLayout.allocatorRegistered`) |
| 9 | `__lock` | 20 | 0 | syscall×2 | `fclose → __ofl_lock → __lock` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 10 | `__lockfile` | 15 | 8 | syscall×2 | `fread → __lockfile` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 11 | `__lseek` | 3 | 0 | __syscall_ret[tail], syscall×1 | `fseek → __fseeko_unlocked → __stdio_seek → __lseek` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 12 | `__malloc_alloc_meta` | 47 | 40 | __errno_location, __mmap, __mprotect, memcpy, syscall×3 | `fopen → __fdopen → malloc → __libc_malloc_impl → __malloc_alloc_meta` | allocator (`ImageLayout.allocatorRegistered`) |
| 13 | `__mmap` | 16 | 56 | __errno_location, __vm_wait, __syscall_ret[tail], syscall×1 | `__mmap` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 14 | `__mprotect` | 4 | 8 | __syscall_ret, syscall×1 | `fopen → __fdopen → malloc → __libc_malloc_impl → __malloc_alloc_meta → __mprotect` | allocator (`ImageLayout.allocatorRegistered`) |
| 15 | `__munmap` | 5 | 24 | __syscall_ret, __vm_wait, syscall×1 | `__munmap` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 16 | `__ofl_add` | 5 | 8 | __ofl_lock, __ofl_unlock | `fopen → __fdopen → __ofl_add` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*` |
| 17 | `__ofl_lock` | 2 | 8 | __lock | `fclose → __ofl_lock` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 18 | `__ofl_unlock` | 1 | 0 | __unlock[tail] | `fclose → __ofl_unlock` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 19 | `__stdio_close` | 5 | 8 | __aio_close, __syscall_ret, syscall×1 | `fclose → __stdio_close` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 20 | `__stdio_read` | 15 | 56 | __syscall_ret, syscall×2 | `fread → __stdio_read` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 21 | `__stdio_seek` | 1 | 0 | __lseek[tail] | `fseek → __fseeko_unlocked → __stdio_seek` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 22 | `__stdio_write` | 17 | 104 | __syscall_ret, syscall×1 | `fread → __toread → __stdio_write` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 23 | `__stdout_write` | 7 | 24 | __stdio_write, syscall×1 | `fread → __toread → __stdout_write` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 24 | `__strchrnul` | 15 | 8 | strlen | `fopen → strchr → __strchrnul` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*` |
| 25 | `__syscall_cp` | 1 | 0 | __syscall_cp_c[tail] | `open → __syscall_cp` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 26 | `__syscall_cp_c` | 3 | 0 | syscall×1 | `open → __syscall_cp → __syscall_cp_c` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 27 | `__syscall_ret` | 4 | 24 | __errno_location | `fopen → __syscall_ret` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 28 | `__toread` | 6 | 8 | __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall] | `fread → __toread` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 29 | `__unlist_locked_file` | 1 | 0 | — | `fclose → __unlist_locked_file` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 30 | `__unlock` | 9 | 0 | syscall×2 | `fclose → __ofl_unlock → __unlock` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 31 | `__unlockfile` | 8 | 0 | syscall×2 | `fread → __unlockfile` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 32 | `__vm_wait` | 1 | 0 | — | `__mmap → __vm_wait` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 33 | `alloc_slot` | 137 | 88 | __malloc_alloc_meta, __mmap, alloc_slot, trap×6 | `fopen → __fdopen → malloc → __libc_malloc_impl → alloc_slot` | allocator (`ImageLayout.allocatorRegistered`) |
| 34 | `close` | 4 | 24 | __aio_close, __syscall_cp, __syscall_ret | `close` | **File (new)**; new `Locality` |
| 35 | `fclose` | 24 | 24 | __lockfile, __ofl_lock, __ofl_unlock, __unlist_locked_file, __unlockfile, fflush, free, __stdio_close[swCall] | `fclose` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 36 | `fflush` | 40 | 24 | __lockfile, __ofl_lock, __ofl_unlock, __unlockfile, fflush, __stdio_seek[swCall], __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall] | `fclose → fflush` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 37 | `fopen` | 19 | 40 | __errno_location, __fdopen, __fmodeflags, __syscall_ret, strchr, syscall×3 | `fopen` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*` |
| 38 | `fread` | 22 | 72 | __lockfile, __toread, __unlockfile, memcpy, __stdio_read[swCall], string_read[swCall] | `fread` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 39 | `free` | 1 | 0 | __libc_free[tail] | `fclose → free` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 40 | `fseek` | 7 | 40 | __fseeko_unlocked, __lockfile, __unlockfile, __fseeko_unlocked[tail] | `fseek` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 41 | `ftell` | 7 | 24 | __ftello_unlocked, __lockfile, __unlockfile, __ftello_unlocked[tail] | `ftell` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 42 | `get_meta` | 28 | 0 | trap×11 | `fclose → free → __libc_free → get_meta` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 43 | `malloc` | 1 | 0 | __libc_malloc_impl[tail] | `fopen → __fdopen → malloc` | allocator (`ImageLayout.allocatorRegistered`) |
| 44 | `memchr` | 24 | 8 | — | `fread → string_read → memchr` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 45 | `memcpy` | 8 | 0 | — | `fread → memcpy` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 46 | `memset` | 14 | 0 | — | `fopen → __fdopen → memset` | allocator (`ImageLayout.allocatorRegistered`) |
| 47 | `nontrivial_free` | 68 | 24 | get_meta, nontrivial_free, trap×5 | `fclose → free → __libc_free → nontrivial_free` | allocator (`ImageLayout.allocatorRegistered`); in `CheckpointLibraryPC` |
| 48 | `open` | 10 | 104 | __syscall_cp, __syscall_ret, syscall×1 | `open` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*`; in `CheckpointLibraryPC` |
| 49 | `sn_write` | 8 | 40 | memcpy | `fread → __toread → sn_write` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 50 | `strchr` | 2 | 8 | __strchrnul | `fopen → strchr` | **File (new)**; ExpiryLocal reused from `CheckpointLocal*` |
| 51 | `string_read` | 6 | 56 | memchr, memcpy | `fread → string_read` | chat (`ChatCode.Symbols.*`); in `CheckpointLibraryPC` |
| 52 | `strlen` | 12 | 0 | — | `fopen → strchr → __strchrnul → strlen` | chat (`ChatCode.Symbols.*`) |
-/

namespace ProvableZdr.Llama2c.Certificates.FileReader.Closure

open X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior

/-- Every in-image function reachable from the file-reader library roots
    (`fopen`, `fread`, `fseek`, `ftell`, `fclose`, `open`, `close`, `__mmap`, `__munmap`)
    via direct calls, tail branches, and lifted indirect-call/branch targets.
    Sorted alphabetically; completely closed in `ProvableZdr.Llama2c.Img`. -/
def fileClosureNames : List Sym := [
  "__aio_close",
  "__errno_location",
  "__fdopen",
  "__fmodeflags",
  "__fseeko_unlocked",
  "__ftello_unlocked",
  "__libc_free",
  "__libc_malloc_impl",
  "__lock",
  "__lockfile",
  "__lseek",
  "__malloc_alloc_meta",
  "__mmap",
  "__mprotect",
  "__munmap",
  "__ofl_add",
  "__ofl_lock",
  "__ofl_unlock",
  "__stdio_close",
  "__stdio_read",
  "__stdio_seek",
  "__stdio_write",
  "__stdout_write",
  "__strchrnul",
  "__syscall_cp",
  "__syscall_cp_c",
  "__syscall_ret",
  "__toread",
  "__unlist_locked_file",
  "__unlock",
  "__unlockfile",
  "__vm_wait",
  "alloc_slot",
  "close",
  "fclose",
  "fflush",
  "fopen",
  "fread",
  "free",
  "fseek",
  "ftell",
  "get_meta",
  "malloc",
  "memchr",
  "memcpy",
  "memset",
  "nontrivial_free",
  "open",
  "sn_write",
  "strchr",
  "string_read",
  "strlen"
]

/-- Membership predicate for the file-reader union closure. -/
abbrev fileMember (f : Sym) : Prop := f ∈ fileClosureNames

/-- Block counts for every function in `fileClosureNames` (0 outside). -/
def fileCount : Sym → Nat
  | "__aio_close" => 1
  | "__errno_location" => 1
  | "__fdopen" => 32
  | "__fmodeflags" => 10
  | "__fseeko_unlocked" => 14
  | "__ftello_unlocked" => 10
  | "__libc_free" => 39
  | "__libc_malloc_impl" => 72
  | "__lock" => 20
  | "__lockfile" => 15
  | "__lseek" => 3
  | "__malloc_alloc_meta" => 47
  | "__mmap" => 16
  | "__mprotect" => 4
  | "__munmap" => 5
  | "__ofl_add" => 5
  | "__ofl_lock" => 2
  | "__ofl_unlock" => 1
  | "__stdio_close" => 5
  | "__stdio_read" => 15
  | "__stdio_seek" => 1
  | "__stdio_write" => 17
  | "__stdout_write" => 7
  | "__strchrnul" => 15
  | "__syscall_cp" => 1
  | "__syscall_cp_c" => 3
  | "__syscall_ret" => 4
  | "__toread" => 6
  | "__unlist_locked_file" => 1
  | "__unlock" => 9
  | "__unlockfile" => 8
  | "__vm_wait" => 1
  | "alloc_slot" => 137
  | "close" => 4
  | "fclose" => 24
  | "fflush" => 40
  | "fopen" => 19
  | "fread" => 22
  | "free" => 1
  | "fseek" => 7
  | "ftell" => 7
  | "get_meta" => 28
  | "malloc" => 1
  | "memchr" => 24
  | "memcpy" => 8
  | "memset" => 14
  | "nontrivial_free" => 68
  | "open" => 10
  | "sn_write" => 8
  | "strchr" => 2
  | "string_read" => 6
  | "strlen" => 12
  | _ => 0

/-- Static entry stack depths for the file-reader union closure from the linked
    frame tables. `__aio_close` (1 block at depth 0, re-exported from `x86proofs`
    and absent from `Frames0`/`Frames1`) falls through to `0`. -/
noncomputable def fileDepth (fn : Sym) (b : Nat) : Nat :=
  let frame := match fn with
    | "__errno_location" => Fn.__errno_location.blockFrame b
    | "__fdopen" => Fn.__fdopen.blockFrame b
    | "__fmodeflags" => Fn.__fmodeflags.blockFrame b
    | "__fseeko_unlocked" => Fn.__fseeko_unlocked.blockFrame b
    | "__ftello_unlocked" => Fn.__ftello_unlocked.blockFrame b
    | "__libc_free" => Fn.__libc_free.blockFrame b
    | "__libc_malloc_impl" => Fn.__libc_malloc_impl.blockFrame b
    | "__lock" => Fn.__lock.blockFrame b
    | "__lockfile" => Fn.__lockfile.blockFrame b
    | "__lseek" => Fn.__lseek.blockFrame b
    | "__malloc_alloc_meta" => Fn.__malloc_alloc_meta.blockFrame b
    | "__mmap" => Fn.__mmap.blockFrame b
    | "__mprotect" => Fn.__mprotect.blockFrame b
    | "__munmap" => Fn.__munmap.blockFrame b
    | "__ofl_add" => Fn.__ofl_add.blockFrame b
    | "__ofl_lock" => Fn.__ofl_lock.blockFrame b
    | "__ofl_unlock" => Fn.__ofl_unlock.blockFrame b
    | "__stdio_close" => Fn.__stdio_close.blockFrame b
    | "__stdio_read" => Fn.__stdio_read.blockFrame b
    | "__stdio_seek" => Fn.__stdio_seek.blockFrame b
    | "__stdio_write" => Fn.__stdio_write.blockFrame b
    | "__stdout_write" => Fn.__stdout_write.blockFrame b
    | "__strchrnul" => Fn.__strchrnul.blockFrame b
    | "__syscall_cp" => Fn.__syscall_cp.blockFrame b
    | "__syscall_cp_c" => Fn.__syscall_cp_c.blockFrame b
    | "__syscall_ret" => Fn.__syscall_ret.blockFrame b
    | "__toread" => Fn.__toread.blockFrame b
    | "__unlist_locked_file" => Fn.__unlist_locked_file.blockFrame b
    | "__unlock" => Fn.__unlock.blockFrame b
    | "__unlockfile" => Fn.__unlockfile.blockFrame b
    | "__vm_wait" => Fn.__vm_wait.blockFrame b
    | "alloc_slot" => Fn.alloc_slot.blockFrame b
    | "close" => Fn.close.blockFrame b
    | "fclose" => Fn.fclose.blockFrame b
    | "fflush" => Fn.fflush.blockFrame b
    | "fopen" => Fn.fopen.blockFrame b
    | "fread" => Fn.fread.blockFrame b
    | "free" => Fn.free.blockFrame b
    | "fseek" => Fn.fseek.blockFrame b
    | "ftell" => Fn.ftell.blockFrame b
    | "get_meta" => Fn.get_meta.blockFrame b
    | "malloc" => Fn.malloc.blockFrame b
    | "memchr" => Fn.memchr.blockFrame b
    | "memcpy" => Fn.memcpy.blockFrame b
    | "memset" => Fn.memset.blockFrame b
    | "nontrivial_free" => Fn.nontrivial_free.blockFrame b
    | "open" => Fn.open_.blockFrame b
    | "sn_write" => Fn.sn_write.blockFrame b
    | "strchr" => Fn.strchr.blockFrame b
    | "string_read" => Fn.string_read.blockFrame b
    | "strlen" => Fn.strlen.blockFrame b
    | _ => none
  (frame.map BlockFrame.depth).getD 0

/-- Maximum static stack depth bound for the file-reader union closure.
    Actual maximum across all 52 functions is 104 (`__stdio_write`, `open`);
    248 matches the allocator stack-floor bound (`0x401000 + 248 + 8 ≤ 0x412056`). -/
def fileMaxDepth : Nat := 248

theorem fileMaxDepth_image : 0x401000 + fileMaxDepth + 8 ≤ 0x412056 := by decide

theorem fileClosureNames_length : fileClosureNames.length = 52 := rfl

theorem fileClosureNames_nodup : fileClosureNames.Nodup := by decide +kernel

/-- On every allocator symbol in `fileClosureNames`, `fileDepth` agrees
    definitionally with `allocatorDepth`. -/
theorem fileDepth_eq_allocatorDepth {f : Sym} (ha : f ∈ allocatorNames)
    (hf : f ∈ fileClosureNames) (b : Nat) :
    fileDepth f b = allocatorDepth f b := by
  simp only [allocatorNames, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; revert hf; decide +kernel) | rfl

/-- On every `chat`-closure symbol in `fileClosureNames`, `fileDepth` agrees
    definitionally with `ChatCode.Closure.chatDepth`. -/
theorem fileDepth_eq_chatDepth {f : Sym} (hc : f ∈ ProvableZdr.Llama2c.Certificates.ChatCode.Closure.chatNames)
    (hf : f ∈ fileClosureNames) (b : Nat) :
    fileDepth f b = ProvableZdr.Llama2c.Certificates.ChatCode.Closure.chatDepth f b := by
  simp only [fileClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals first | (exfalso; revert hc; decide +kernel) | rfl

end ProvableZdr.Llama2c.Certificates.FileReader.Closure
