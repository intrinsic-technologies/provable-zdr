import ProvableZdr.Llama2c.Img.Frames0
import ProvableZdr.Llama2c.Img.Frames1
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorSymbols

/-! Static call-graph closure of `chat` in the frozen linked image (`ProvableZdr.Llama2c.Img`).

## Summary
- **In-image reachable functions (`chatNames`):** 114 functions, 3,472 blocks.
- **Non-image external target:** 1 weak null symbol `fn_0` (`0x0`, undefined `__cxa_finalize`),
  called only from `__do_global_dtors_aux` block 2 under the unreachable `encode → exit` error path.
  `Img.image.entry "fn_0" = none`, so `fn_0` cannot be registered.
- **Excluding the unreachable `encode → exit` error path (`chatNoExitNames`):** 105 functions, 3,420 blocks.
  The 9 exit-only functions (52 blocks) are `_Exit`, `__do_global_dtors_aux`, `__funcs_on_exit`,
  `__libc_exit_fini`, `__stdio_exit`, `_fini`, `close_file`, `deregister_tm_clones`, `exit`.
- **Already `Registered` (with `BlockCertificate`, `Locality`, `Registered` in `Mallocng.ScratchDepth.Interior`):**
  18 of the 20 `allocatorNames` functions (475 blocks). (`calloc` and `__malloc_allzerop` are not
  reachable from `chat`.)
- **Remaining non-allocator functions:** 96 functions, 2,997 blocks (87 functions / 2,945 blocks excluding `exit`).
  - 15 of these already have `ExpiryLocal` proofs in `ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocal*`.
  - 14 of these are already in `CheckpointLibraryPC.certificate` (`ProvableZdr.Llama2c.Musl.Stdio.LibrarySites`).
  - 10 of these have `SiteFacts` PC exclusion in `EncodeTravel.lean`
    (not yet merged; no `RegisteredFor`, `ExpiryLocal`, or `ClosureCertificate`).
- **Depth / frame anomalies (generalizations needed in `Stdio.Interior` and `Mallocng.ScratchDepth.Interior`):**
  - 12 non-allocator functions have max static stack depth `> 248` (current hardcoded `CheckedBlock.within` bound):
    `vsnprintf` (280), `cycle` (296), `pad.part.0` (296), `forward` (360), `vfprintf` (408),
    `vfscanf` (408), `__rem_pio2_large` (696), `__qsort_r` (920), `sift` (1016), `trinkle` (1048),
    `chat` (2376), `decfloat` (8344).
  - `printf_core` (572 blocks) has NO static frame table in `Frames0`/`Frames1` because of its dynamic
    VLA (`sub rsp, rax` at `code 732`, restored via `mov rsp, [rbp - 0x120]` and `lea rsp, [rbp - 0x28]`).
  - `_Exit` (6 blocks, exit-only) has NO frame table in `Frames0`/`Frames1` and dead RSP on all 6 blocks.
  - 11 non-allocator functions have `switchCall` edges; 6 have `switchBr` edges (`VM.functionEdges` or
    intra-function `VM.tableEdges`).
  - 7 non-allocator functions have dead-RSP blocks from `cutBlock` (x87 cuts in `runq-musl.policy.json`
    or post-`exit`/`_Exit` cuts) or empty `switchBr`, which require extending `DeadBlock` beyond `trap`/`jump`.
  - `__qsort_r` uses 4 `pushImm8Effect` instructions not yet handled by `DepthTactic.allocator_stack_update`.
- **Indirect-call / table audit:** Every `switchCall` and `switchBr` in the lifted image matches
  `runq-musl.policy.json`. `vfprintf`/`printf_core`/`vfscanf`/`pop_arg` jump tables are purely
  intra-function (`VM.tableEdges`). All FILE callbacks (`__stdio_read`, `string_read`, `__stdio_write`,
  `__stdout_write`, `sn_write`, `__stdio_seek`) and `qsort`/`bsearch` comparators (`wrapper_cmp`,
  `compare_tokens`, `compare`) are included. Zero function-symbol relocations inside the closure target
  a function outside `chatNames ∪ {"fn_0"}`.
- **Closure check:** Verified independently by `tools/check_chat_closure.py` against `ProvableZdr/Llama2c/Img/Fn/*.lean`
  and `Frames0`/`Frames1` (kept out of `Closure.lean` so per-function registration modules can import
  `chatNames` and `chatDepth` without pulling in all 176 generated `Fn` modules).

## Complete Census Table (114 in-image functions + 1 external weak null `fn_0`)

| # | Function | Blocks | MaxDepth | Callees (direct / tail / switch) | Why Reached (shortest path from `chat`) | Existing Proofs / Notes |
|---:|---|---:|---:|---|---|---|
| 1 | `_Exit` | 6 | — | syscall×2 | `chat → encode → exit → _Exit` | none; exit-only; NO_FRAME_TABLE; deadRSP=6 |
| 2 | `__cosdf` | 2 | 0 | — | `chat → forward → sincosf → __cosdf` | none |
| 3 | `__do_global_dtors_aux` | 6 | 8 | deregister_tm_clones, fn_0 | `chat → encode → exit → __libc_exit_fini → __do_global_dtors_aux` | none; exit-only |
| 4 | `__errno_location` | 1 | 0 | — | `chat → malloc → __libc_malloc_impl → __errno_location` | allocatorNames (Registered + BlockCert + Locality) |
| 5 | `__floatscan` | 237 | 152 | __errno_location, __shgetc, __shlim, decfloat[tail], cutBlock×40 | `chat → sscanf → vsscanf → vfscanf → __floatscan` | none; deadRSP=51 |
| 6 | `__funcs_on_exit` | 1 | 0 | — | `chat → encode → exit → __funcs_on_exit` | none; exit-only |
| 7 | `__fwritex` | 18 | 40 | __towrite, memcpy, __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall], __stdio_write[swBr], __stdout_write[swBr], sn_write[swBr] | `chat → encode → fwrite → __fwritex` | none |
| 8 | `__intscan` | 126 | 72 | __errno_location, __shgetc, __shlim | `chat → sscanf → vsscanf → vfscanf → __intscan` | none |
| 9 | `__lctrans` | 1 | 0 | __lctrans_impl[tail] | `chat → printf → vfprintf → printf_core → strerror → __strerror_l → __lctrans` | none |
| 10 | `__lctrans_impl` | 1 | 0 | — | `chat → printf → vfprintf → printf_core → strerror → __strerror_l → __lctrans → __lctrans_impl` | none |
| 11 | `__libc_exit_fini` | 4 | 24 | _fini[tail], __do_global_dtors_aux[swCall] | `chat → encode → exit → __libc_exit_fini` | none; exit-only |
| 12 | `__libc_free` | 39 | 40 | __errno_location, __lock, __munmap, __unlock, get_meta, nontrivial_free, trap×7 | `chat → free → __libc_free` | allocatorNames (Registered + BlockCert + Locality) |
| 13 | `__libc_malloc_impl` | 72 | 72 | __errno_location, __lock, __malloc_alloc_meta, __mmap, __munmap, __unlock, alloc_slot, trap×2 | `chat → malloc → __libc_malloc_impl` | allocatorNames (Registered + BlockCert + Locality) |
| 14 | `__libc_realloc` | 82 | 72 | __errno_location, __libc_free, __libc_malloc_impl, __mremap, memcpy, __libc_malloc_impl[tail], trap×18 | `chat → sscanf → vsscanf → vfscanf → realloc → __libc_realloc` | none; deadRSP=19 |
| 15 | `__lock` | 20 | 0 | syscall×2 | `chat → fflush → __ofl_lock → __lock` | allocatorNames (Registered + BlockCert + Locality) |
| 16 | `__lockfile` | 15 | 8 | syscall×2 | `chat → fflush → __lockfile` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 17 | `__lseek` | 3 | 0 | __syscall_ret[tail], syscall×1 | `chat → fflush → __stdio_seek → __lseek` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 18 | `__malloc_alloc_meta` | 47 | 40 | __errno_location, __mmap, __mprotect, memcpy, syscall×3 | `chat → malloc → __libc_malloc_impl → __malloc_alloc_meta` | allocatorNames (Registered + BlockCert + Locality) |
| 19 | `__math_invalidf` | 1 | 0 | — | `chat → forward → powf → __math_invalidf` | none |
| 20 | `__math_oflowf` | 1 | 0 | __math_xflowf[tail] | `chat → forward → expf → __math_oflowf` | none |
| 21 | `__math_uflowf` | 1 | 0 | __math_xflowf[tail] | `chat → forward → expf → __math_uflowf` | none |
| 22 | `__math_xflowf` | 3 | 0 | — | `chat → forward → expf → __math_oflowf → __math_xflowf` | none |
| 23 | `__mmap` | 16 | 56 | __errno_location, __vm_wait, __syscall_ret[tail], syscall×1 | `chat → malloc → __libc_malloc_impl → __mmap` | allocatorNames (Registered + BlockCert + Locality) |
| 24 | `__mprotect` | 4 | 8 | __syscall_ret, syscall×1 | `chat → malloc → __libc_malloc_impl → __malloc_alloc_meta → __mprotect` | allocatorNames (Registered + BlockCert + Locality) |
| 25 | `__mremap` | 10 | 120 | __errno_location, __syscall_ret, __vm_wait, syscall×1 | `chat → sscanf → vsscanf → vfscanf → realloc → __libc_realloc → __mremap` | none |
| 26 | `__munmap` | 5 | 24 | __syscall_ret, __vm_wait, syscall×1 | `chat → malloc → __libc_malloc_impl → __munmap` | allocatorNames (Registered + BlockCert + Locality) |
| 27 | `__ofl_lock` | 2 | 8 | __lock | `chat → fflush → __ofl_lock` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 28 | `__ofl_unlock` | 1 | 0 | __unlock[tail] | `chat → fflush → __ofl_unlock` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 29 | `__overflow` | 12 | 24 | __towrite, __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall] | `chat → putchar → __overflow` | none |
| 30 | `__qsort_r` | 41 | 920 | sift, trinkle | `chat → encode → qsort → __qsort_r` | EncodeTravel (SiteFacts PC); depth=920>248 |
| 31 | `__rem_pio2_large` | 123 | 696 | floor, scalbn | `chat → forward → sincosf → __rem_pio2f → __rem_pio2_large` | none; depth=696>248 |
| 32 | `__rem_pio2f` | 13 | 40 | __rem_pio2_large | `chat → forward → sincosf → __rem_pio2f` | none |
| 33 | `__shgetc` | 10 | 24 | __uflow | `chat → sscanf → vsscanf → vfscanf → __shgetc` | none |
| 34 | `__shlim` | 3 | 0 | — | `chat → sscanf → vsscanf → vfscanf → __shlim` | none |
| 35 | `__sindf` | 2 | 0 | — | `chat → forward → sincosf → __sindf` | none |
| 36 | `__stdio_exit` | 8 | 8 | __ofl_lock, close_file, close_file[tail] | `chat → encode → exit → __stdio_exit` | none; exit-only |
| 37 | `__stdio_read` | 15 | 56 | __syscall_ret, syscall×2 | `chat → fgets → __uflow → __stdio_read` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 38 | `__stdio_seek` | 1 | 0 | __lseek[tail] | `chat → fflush → __stdio_seek` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 39 | `__stdio_write` | 17 | 104 | __syscall_ret, syscall×1 | `chat → fflush → __stdio_write` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 40 | `__stdout_write` | 7 | 24 | __stdio_write, syscall×1 | `chat → fflush → __stdout_write` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 41 | `__stpcpy` | 11 | 0 | — | `chat → strcpy → __stpcpy` | none |
| 42 | `__strerror_l` | 3 | 0 | __lctrans[tail] | `chat → printf → vfprintf → printf_core → strerror → __strerror_l` | none |
| 43 | `__syscall_ret` | 4 | 24 | __errno_location | `chat → fflush → __stdio_write → __syscall_ret` | allocatorNames (Registered + BlockCert + Locality) |
| 44 | `__toread` | 6 | 8 | __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall] | `chat → fgets → __uflow → __toread` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 45 | `__towrite` | 3 | 0 | — | `chat → printf → vfprintf → __towrite` | none |
| 46 | `__uflow` | 7 | 24 | __toread, __stdio_read[swCall], string_read[swCall] | `chat → fgets → __uflow` | none |
| 47 | `__unlock` | 9 | 0 | syscall×2 | `chat → fflush → __ofl_unlock → __unlock` | allocatorNames (Registered + BlockCert + Locality) |
| 48 | `__unlockfile` | 8 | 0 | syscall×2 | `chat → fflush → __unlockfile` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 49 | `__vm_wait` | 1 | 0 | — | `chat → malloc → __libc_malloc_impl → __mmap → __vm_wait` | allocatorNames (Registered + BlockCert + Locality) |
| 50 | `_fini` | 1 | 0 | — | `chat → encode → exit → __libc_exit_fini → _fini` | none; exit-only |
| 51 | `alloc_slot` | 137 | 88 | __malloc_alloc_meta, __mmap, alloc_slot, trap×6 | `chat → malloc → __libc_malloc_impl → alloc_slot` | allocatorNames (Registered + BlockCert + Locality) |
| 52 | `arg_n` | 15 | 0 | — | `chat → sscanf → vsscanf → vfscanf → arg_n` | none |
| 53 | `bsearch` | 9 | 72 | compare_tokens[swCall] | `chat → encode → bsearch` | EncodeTravel (SiteFacts PC) |
| 54 | `chat` | 114 | 2376 | encode, fflush, fgets, forward, malloc, printf, putchar, sample.part.0, sprintf, sscanf, strcpy, strlen, free[tail] | `chat` | none; depth=2376>248 |
| 55 | `close_file` | 10 | 8 | __lockfile, __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall], __stdio_seek[swBr] | `chat → encode → exit → __stdio_exit → close_file` | none; exit-only |
| 56 | `compare` | 3 | 0 | — | `chat → encode → qsort → __qsort_r → sift → wrapper_cmp → compare` | none |
| 57 | `compare_tokens` | 1 | 0 | strcmp[tail] | `chat → encode → bsearch → compare_tokens` | EncodeTravel (SiteFacts PC) |
| 58 | `cycle` | 11 | 296 | memcpy | `chat → encode → qsort → __qsort_r → sift → cycle` | EncodeTravel (SiteFacts PC); depth=296>248 |
| 59 | `decfloat` | 211 | 8344 | __errno_location, __shgetc, __shlim, scanexp, cutBlock×42 | `chat → sscanf → vsscanf → vfscanf → __floatscan → decfloat` | none; depth=8344>248; deadRSP=37 |
| 60 | `deregister_tm_clones` | 4 | 0 | (1 local switchBr) | `chat → encode → exit → __libc_exit_fini → __do_global_dtors_aux → deregister_tm_clones` | none; exit-only; deadRSP=1 |
| 61 | `encode` | 55 | 88 | bsearch, exit, fwrite, malloc, qsort, sprintf, free[tail], cutBlock×1 | `chat → encode` | EncodeTravel (SiteFacts PC); deadRSP=1 |
| 62 | `exit` | 12 | 8 | _Exit, __funcs_on_exit, __libc_exit_fini, __stdio_exit, syscall×1, trap×1, cutBlock×1 | `chat → encode → exit` | none; exit-only; deadRSP=6 |
| 63 | `expf` | 11 | 0 | __math_oflowf[tail], __math_uflowf[tail] | `chat → forward → expf` | none |
| 64 | `fflush` | 40 | 24 | __lockfile, __ofl_lock, __ofl_unlock, __unlockfile, fflush, __stdio_seek[swCall], __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall] | `chat → fflush` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 65 | `fgets` | 37 | 72 | __lockfile, __uflow, __unlockfile, memchr, memcpy | `chat → fgets` | none |
| 66 | `floor` | 10 | 0 | — | `chat → forward → sincosf → __rem_pio2f → __rem_pio2_large → floor` | none |
| 67 | `forward` | 233 | 360 | expf, matmul, memcpy, memset, powf, quantize, sincosf, sqrtf | `chat → forward` | none; depth=360>248 |
| 68 | `free` | 1 | 0 | __libc_free[tail] | `chat → free` | allocatorNames (Registered + BlockCert + Locality) |
| 69 | `fwrite` | 12 | 56 | __fwritex, __lockfile, __unlockfile | `chat → encode → fwrite` | none |
| 70 | `get_meta` | 28 | 0 | trap×11 | `chat → free → __libc_free → get_meta` | allocatorNames (Registered + BlockCert + Locality) |
| 71 | `locking_putc.constprop.0` | 16 | 8 | __lockfile, __overflow, syscall×2 | `chat → putchar → locking_putc.constprop.0` | none |
| 72 | `malloc` | 1 | 0 | __libc_malloc_impl[tail] | `chat → malloc` | allocatorNames (Registered + BlockCert + Locality) |
| 73 | `matmul` | 29 | 48 | — | `chat → forward → matmul` | none |
| 74 | `mbrtowc` | 23 | 24 | __errno_location | `chat → sscanf → vsscanf → vfscanf → mbrtowc` | none |
| 75 | `mbsinit` | 3 | 0 | — | `chat → sscanf → vsscanf → vfscanf → mbsinit` | none |
| 76 | `memchr` | 24 | 8 | — | `chat → fgets → memchr` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 77 | `memcpy` | 8 | 0 | — | `chat → fgets → memcpy` | allocatorNames (Registered + BlockCert + Locality) |
| 78 | `memset` | 14 | 0 | — | `chat → forward → memset` | allocatorNames (Registered + BlockCert + Locality) |
| 79 | `nontrivial_free` | 68 | 24 | get_meta, nontrivial_free, trap×5 | `chat → free → __libc_free → nontrivial_free` | allocatorNames (Registered + BlockCert + Locality) |
| 80 | `pad.part.0` | 11 | 296 | __fwritex, memset | `chat → printf → vfprintf → printf_core → pad.part.0` | none; depth=296>248 |
| 81 | `pop_arg` | 36 | 0 | (1 local switchBr), cutBlock×2 | `chat → printf → vfprintf → printf_core → pop_arg` | none; deadRSP=5 |
| 82 | `powf` | 41 | 0 | __math_invalidf[tail], __math_oflowf[tail], __math_uflowf[tail] | `chat → forward → powf` | none |
| 83 | `printf` | 4 | 216 | vfprintf | `chat → printf` | none |
| 84 | `printf_core` | 572 | — | __errno_location, __fwritex, pad.part.0, pop_arg, strerror, strnlen, wctomb, (2 local switchBr), cutBlock×33 | `chat → printf → vfprintf → printf_core` | none; NO_FRAME_TABLE |
| 85 | `putchar` | 8 | 0 | __overflow[tail], locking_putc.constprop.0[tail] | `chat → putchar` | none |
| 86 | `qsort` | 1 | 0 | __qsort_r[tail] | `chat → encode → qsort` | EncodeTravel (SiteFacts PC) |
| 87 | `quantize` | 15 | 72 | roundf | `chat → forward → quantize` | none |
| 88 | `realloc` | 1 | 0 | __libc_realloc[tail] | `chat → sscanf → vsscanf → vfscanf → realloc` | none |
| 89 | `roundf` | 12 | 0 | — | `chat → forward → quantize → roundf` | none |
| 90 | `sample.part.0` | 43 | 72 | expf, sample_topp[tail] | `chat → sample.part.0` | none |
| 91 | `sample_topp` | 21 | 40 | qsort | `chat → sample.part.0 → sample_topp` | none |
| 92 | `scalbn` | 9 | 0 | — | `chat → forward → sincosf → __rem_pio2f → __rem_pio2_large → scalbn` | none |
| 93 | `scanexp` | 46 | 40 | __shgetc | `chat → sscanf → vsscanf → vfscanf → __floatscan → decfloat → scanexp` | none |
| 94 | `sift` | 14 | 1016 | cycle, wrapper_cmp[swCall] | `chat → encode → qsort → __qsort_r → sift` | EncodeTravel (SiteFacts PC); depth=1016>248 |
| 95 | `sincosf` | 49 | 72 | __cosdf, __rem_pio2f, __sindf | `chat → forward → sincosf` | none |
| 96 | `sn_write` | 8 | 40 | memcpy | `chat → fflush → sn_write` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 97 | `sprintf` | 4 | 216 | vsprintf | `chat → sprintf` | none |
| 98 | `sqrtf` | 1 | 0 | — | `chat → forward → sqrtf` | none |
| 99 | `sscanf` | 4 | 216 | vsscanf | `chat → sscanf` | none |
| 100 | `strcmp` | 6 | 0 | — | `chat → encode → bsearch → compare_tokens → strcmp` | EncodeTravel (SiteFacts PC) |
| 101 | `strcpy` | 2 | 8 | __stpcpy | `chat → strcpy` | none |
| 102 | `strerror` | 1 | 0 | __strerror_l[tail] | `chat → printf → vfprintf → printf_core → strerror` | none |
| 103 | `string_read` | 6 | 56 | memchr, memcpy | `chat → fgets → __uflow → string_read` | CheckpointLocal* (ExpiryLocal); CheckpointLibraryPC (ClosureCertificate) |
| 104 | `strlen` | 12 | 0 | — | `chat → strlen` | CheckpointLocal* (ExpiryLocal); EncodeTravel (SiteFacts PC) |
| 105 | `strnlen` | 2 | 24 | memchr | `chat → printf → vfprintf → printf_core → strnlen` | none |
| 106 | `trinkle` | 24 | 1048 | cycle, sift[tail], wrapper_cmp[swCall] | `chat → encode → qsort → __qsort_r → trinkle` | EncodeTravel (SiteFacts PC); depth=1048>248 |
| 107 | `vfprintf` | 27 | 408 | __lockfile, __towrite, __unlockfile, printf_core, __stdio_write[swCall], __stdout_write[swCall], sn_write[swCall] | `chat → printf → vfprintf` | none; depth=408>248 |
| 108 | `vfscanf` | 288 | 408 | __floatscan, __intscan, __lockfile, __shgetc, __shlim, __toread, __unlockfile, arg_n, free, malloc, mbrtowc, mbsinit, memset, realloc, (3 local switchBr), cutBlock×5 | `chat → sscanf → vsscanf → vfscanf` | none; depth=408>248; deadRSP=3 |
| 109 | `vsnprintf` | 6 | 280 | vfprintf | `chat → sprintf → vsprintf → vsnprintf` | none; depth=280>248 |
| 110 | `vsprintf` | 1 | 0 | vsnprintf[tail] | `chat → sprintf → vsprintf` | none |
| 111 | `vsscanf` | 4 | 248 | vfscanf | `chat → sscanf → vsscanf` | none |
| 112 | `wcrtomb` | 18 | 8 | __errno_location | `chat → printf → vfprintf → printf_core → wctomb → wcrtomb` | none |
| 113 | `wctomb` | 4 | 8 | wcrtomb | `chat → printf → vfprintf → printf_core → wctomb` | none |
| 114 | `wrapper_cmp` | 1 | 0 | compare[swBr], compare_tokens[swBr] | `chat → encode → qsort → __qsort_r → sift → wrapper_cmp` | none |
| — | `fn_0` (not in image) | — | — | — | `chat → encode → exit → __libc_exit_fini → __do_global_dtors_aux → fn_0` | weak null `0x0` (`__cxa_finalize`); `image.entry "fn_0" = none` |
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Closure

open X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior

/-- Every in-image function reachable from `chat` via direct calls, tail edges,
    and lifted indirect-call/branch targets (`switchCall`, `switchBr`).
    Sorted alphabetically; excludes the non-image weak null symbol `fn_0`. -/
def chatNames : List Sym := [
  "_Exit",
  "__cosdf",
  "__do_global_dtors_aux",
  "__errno_location",
  "__floatscan",
  "__funcs_on_exit",
  "__fwritex",
  "__intscan",
  "__lctrans",
  "__lctrans_impl",
  "__libc_exit_fini",
  "__libc_free",
  "__libc_malloc_impl",
  "__libc_realloc",
  "__lock",
  "__lockfile",
  "__lseek",
  "__malloc_alloc_meta",
  "__math_invalidf",
  "__math_oflowf",
  "__math_uflowf",
  "__math_xflowf",
  "__mmap",
  "__mprotect",
  "__mremap",
  "__munmap",
  "__ofl_lock",
  "__ofl_unlock",
  "__overflow",
  "__qsort_r",
  "__rem_pio2_large",
  "__rem_pio2f",
  "__shgetc",
  "__shlim",
  "__sindf",
  "__stdio_exit",
  "__stdio_read",
  "__stdio_seek",
  "__stdio_write",
  "__stdout_write",
  "__stpcpy",
  "__strerror_l",
  "__syscall_ret",
  "__toread",
  "__towrite",
  "__uflow",
  "__unlock",
  "__unlockfile",
  "__vm_wait",
  "_fini",
  "alloc_slot",
  "arg_n",
  "bsearch",
  "chat",
  "close_file",
  "compare",
  "compare_tokens",
  "cycle",
  "decfloat",
  "deregister_tm_clones",
  "encode",
  "exit",
  "expf",
  "fflush",
  "fgets",
  "floor",
  "forward",
  "free",
  "fwrite",
  "get_meta",
  "locking_putc.constprop.0",
  "malloc",
  "matmul",
  "mbrtowc",
  "mbsinit",
  "memchr",
  "memcpy",
  "memset",
  "nontrivial_free",
  "pad.part.0",
  "pop_arg",
  "powf",
  "printf",
  "printf_core",
  "putchar",
  "qsort",
  "quantize",
  "realloc",
  "roundf",
  "sample.part.0",
  "sample_topp",
  "scalbn",
  "scanexp",
  "sift",
  "sincosf",
  "sn_write",
  "sprintf",
  "sqrtf",
  "sscanf",
  "strcmp",
  "strcpy",
  "strerror",
  "string_read",
  "strlen",
  "strnlen",
  "trinkle",
  "vfprintf",
  "vfscanf",
  "vsnprintf",
  "vsprintf",
  "vsscanf",
  "wcrtomb",
  "wctomb",
  "wrapper_cmp"]

/-- Membership predicate for the full in-image `chat` closure. -/
abbrev chatMember (f : Sym) : Prop := f ∈ chatNames

/-- The 105 in-image functions reachable from `chat` without crossing `encode`'s
    unreachable `text == NULL` `exit` error branch. -/
def chatNoExitNames : List Sym := [
  "__cosdf",
  "__errno_location",
  "__floatscan",
  "__fwritex",
  "__intscan",
  "__lctrans",
  "__lctrans_impl",
  "__libc_free",
  "__libc_malloc_impl",
  "__libc_realloc",
  "__lock",
  "__lockfile",
  "__lseek",
  "__malloc_alloc_meta",
  "__math_invalidf",
  "__math_oflowf",
  "__math_uflowf",
  "__math_xflowf",
  "__mmap",
  "__mprotect",
  "__mremap",
  "__munmap",
  "__ofl_lock",
  "__ofl_unlock",
  "__overflow",
  "__qsort_r",
  "__rem_pio2_large",
  "__rem_pio2f",
  "__shgetc",
  "__shlim",
  "__sindf",
  "__stdio_read",
  "__stdio_seek",
  "__stdio_write",
  "__stdout_write",
  "__stpcpy",
  "__strerror_l",
  "__syscall_ret",
  "__toread",
  "__towrite",
  "__uflow",
  "__unlock",
  "__unlockfile",
  "__vm_wait",
  "alloc_slot",
  "arg_n",
  "bsearch",
  "chat",
  "compare",
  "compare_tokens",
  "cycle",
  "decfloat",
  "encode",
  "expf",
  "fflush",
  "fgets",
  "floor",
  "forward",
  "free",
  "fwrite",
  "get_meta",
  "locking_putc.constprop.0",
  "malloc",
  "matmul",
  "mbrtowc",
  "mbsinit",
  "memchr",
  "memcpy",
  "memset",
  "nontrivial_free",
  "pad.part.0",
  "pop_arg",
  "powf",
  "printf",
  "printf_core",
  "putchar",
  "qsort",
  "quantize",
  "realloc",
  "roundf",
  "sample.part.0",
  "sample_topp",
  "scalbn",
  "scanexp",
  "sift",
  "sincosf",
  "sn_write",
  "sprintf",
  "sqrtf",
  "sscanf",
  "strcmp",
  "strcpy",
  "strerror",
  "string_read",
  "strlen",
  "strnlen",
  "trinkle",
  "vfprintf",
  "vfscanf",
  "vsnprintf",
  "vsprintf",
  "vsscanf",
  "wcrtomb",
  "wctomb",
  "wrapper_cmp"]

/-- Block counts for every in-image function in `chatNames` (0 outside). -/
def chatCount : Sym → Nat
  | "_Exit" => 6
  | "__cosdf" => 2
  | "__do_global_dtors_aux" => 6
  | "__errno_location" => 1
  | "__floatscan" => 237
  | "__funcs_on_exit" => 1
  | "__fwritex" => 18
  | "__intscan" => 126
  | "__lctrans" => 1
  | "__lctrans_impl" => 1
  | "__libc_exit_fini" => 4
  | "__libc_free" => 39
  | "__libc_malloc_impl" => 72
  | "__libc_realloc" => 82
  | "__lock" => 20
  | "__lockfile" => 15
  | "__lseek" => 3
  | "__malloc_alloc_meta" => 47
  | "__math_invalidf" => 1
  | "__math_oflowf" => 1
  | "__math_uflowf" => 1
  | "__math_xflowf" => 3
  | "__mmap" => 16
  | "__mprotect" => 4
  | "__mremap" => 10
  | "__munmap" => 5
  | "__ofl_lock" => 2
  | "__ofl_unlock" => 1
  | "__overflow" => 12
  | "__qsort_r" => 41
  | "__rem_pio2_large" => 123
  | "__rem_pio2f" => 13
  | "__shgetc" => 10
  | "__shlim" => 3
  | "__sindf" => 2
  | "__stdio_exit" => 8
  | "__stdio_read" => 15
  | "__stdio_seek" => 1
  | "__stdio_write" => 17
  | "__stdout_write" => 7
  | "__stpcpy" => 11
  | "__strerror_l" => 3
  | "__syscall_ret" => 4
  | "__toread" => 6
  | "__towrite" => 3
  | "__uflow" => 7
  | "__unlock" => 9
  | "__unlockfile" => 8
  | "__vm_wait" => 1
  | "_fini" => 1
  | "alloc_slot" => 137
  | "arg_n" => 15
  | "bsearch" => 9
  | "chat" => 114
  | "close_file" => 10
  | "compare" => 3
  | "compare_tokens" => 1
  | "cycle" => 11
  | "decfloat" => 211
  | "deregister_tm_clones" => 4
  | "encode" => 55
  | "exit" => 12
  | "expf" => 11
  | "fflush" => 40
  | "fgets" => 37
  | "floor" => 10
  | "forward" => 233
  | "free" => 1
  | "fwrite" => 12
  | "get_meta" => 28
  | "locking_putc.constprop.0" => 16
  | "malloc" => 1
  | "matmul" => 29
  | "mbrtowc" => 23
  | "mbsinit" => 3
  | "memchr" => 24
  | "memcpy" => 8
  | "memset" => 14
  | "nontrivial_free" => 68
  | "pad.part.0" => 11
  | "pop_arg" => 36
  | "powf" => 41
  | "printf" => 4
  | "printf_core" => 572
  | "putchar" => 8
  | "qsort" => 1
  | "quantize" => 15
  | "realloc" => 1
  | "roundf" => 12
  | "sample.part.0" => 43
  | "sample_topp" => 21
  | "scalbn" => 9
  | "scanexp" => 46
  | "sift" => 14
  | "sincosf" => 49
  | "sn_write" => 8
  | "sprintf" => 4
  | "sqrtf" => 1
  | "sscanf" => 4
  | "strcmp" => 6
  | "strcpy" => 2
  | "strerror" => 1
  | "string_read" => 6
  | "strlen" => 12
  | "strnlen" => 2
  | "trinkle" => 24
  | "vfprintf" => 27
  | "vfscanf" => 288
  | "vsnprintf" => 6
  | "vsprintf" => 1
  | "vsscanf" => 4
  | "wcrtomb" => 18
  | "wctomb" => 4
  | "wrapper_cmp" => 1
  | _ => 0

/-- Candidate entry stack depths for the `chat` closure from the linked frame tables.
    Analogous to `allocatorDepth`; the two in-image functions absent from `Frames0`/`Frames1`
    (`_Exit` and dynamic-VLA `printf_core`) fall through to `0`. For `__floatscan` and
    `decfloat`, statically unreachable post-cut blocks omitted from `Frames0`/`Frames1`
    receive their consistent static frame depth (`152`/`168` and `8344`/`8360`). -/
noncomputable def chatDepth (fn : Sym) (b : Nat) : Nat :=
  let frame := match fn with
    | "__cosdf" => Fn.__cosdf.blockFrame b
    | "__do_global_dtors_aux" => Fn.__do_global_dtors_aux.blockFrame b
    | "__errno_location" => Fn.__errno_location.blockFrame b
    | "__floatscan" => Fn.__floatscan.blockFrame b
    | "__funcs_on_exit" => Fn.__funcs_on_exit.blockFrame b
    | "__fwritex" => Fn.__fwritex.blockFrame b
    | "__intscan" => Fn.__intscan.blockFrame b
    | "__lctrans" => Fn.__lctrans.blockFrame b
    | "__lctrans_impl" => Fn.__lctrans_impl.blockFrame b
    | "__libc_exit_fini" => Fn.__libc_exit_fini.blockFrame b
    | "__libc_free" => Fn.__libc_free.blockFrame b
    | "__libc_malloc_impl" => Fn.__libc_malloc_impl.blockFrame b
    | "__libc_realloc" => Fn.__libc_realloc.blockFrame b
    | "__lock" => Fn.__lock.blockFrame b
    | "__lockfile" => Fn.__lockfile.blockFrame b
    | "__lseek" => Fn.__lseek.blockFrame b
    | "__malloc_alloc_meta" => Fn.__malloc_alloc_meta.blockFrame b
    | "__math_invalidf" => Fn.__math_invalidf.blockFrame b
    | "__math_oflowf" => Fn.__math_oflowf.blockFrame b
    | "__math_uflowf" => Fn.__math_uflowf.blockFrame b
    | "__math_xflowf" => Fn.__math_xflowf.blockFrame b
    | "__mmap" => Fn.__mmap.blockFrame b
    | "__mprotect" => Fn.__mprotect.blockFrame b
    | "__mremap" => Fn.__mremap.blockFrame b
    | "__munmap" => Fn.__munmap.blockFrame b
    | "__ofl_lock" => Fn.__ofl_lock.blockFrame b
    | "__ofl_unlock" => Fn.__ofl_unlock.blockFrame b
    | "__overflow" => Fn.__overflow.blockFrame b
    | "__qsort_r" => Fn.__qsort_r.blockFrame b
    | "__rem_pio2_large" => Fn.__rem_pio2_large.blockFrame b
    | "__rem_pio2f" => Fn.__rem_pio2f.blockFrame b
    | "__shgetc" => Fn.__shgetc.blockFrame b
    | "__shlim" => Fn.__shlim.blockFrame b
    | "__sindf" => Fn.__sindf.blockFrame b
    | "__stdio_exit" => Fn.__stdio_exit.blockFrame b
    | "__stdio_read" => Fn.__stdio_read.blockFrame b
    | "__stdio_seek" => Fn.__stdio_seek.blockFrame b
    | "__stdio_write" => Fn.__stdio_write.blockFrame b
    | "__stdout_write" => Fn.__stdout_write.blockFrame b
    | "__stpcpy" => Fn.__stpcpy.blockFrame b
    | "__strerror_l" => Fn.__strerror_l.blockFrame b
    | "__syscall_ret" => Fn.__syscall_ret.blockFrame b
    | "__toread" => Fn.__toread.blockFrame b
    | "__towrite" => Fn.__towrite.blockFrame b
    | "__uflow" => Fn.__uflow.blockFrame b
    | "__unlock" => Fn.__unlock.blockFrame b
    | "__unlockfile" => Fn.__unlockfile.blockFrame b
    | "__vm_wait" => Fn.__vm_wait.blockFrame b
    | "_fini" => Fn._fini.blockFrame b
    | "alloc_slot" => Fn.alloc_slot.blockFrame b
    | "arg_n" => Fn.arg_n.blockFrame b
    | "bsearch" => Fn.bsearch.blockFrame b
    | "chat" => Fn.chat.blockFrame b
    | "close_file" => Fn.close_file.blockFrame b
    | "compare" => Fn.compare.blockFrame b
    | "compare_tokens" => Fn.compare_tokens.blockFrame b
    | "cycle" => Fn.cycle.blockFrame b
    | "decfloat" => Fn.decfloat.blockFrame b
    | "deregister_tm_clones" => Fn.deregister_tm_clones.blockFrame b
    | "encode" => Fn.encode.blockFrame b
    | "exit" => Fn.exit.blockFrame b
    | "expf" => Fn.expf.blockFrame b
    | "fflush" => Fn.fflush.blockFrame b
    | "fgets" => Fn.fgets.blockFrame b
    | "floor" => Fn.floor.blockFrame b
    | "forward" => Fn.forward.blockFrame b
    | "free" => Fn.free.blockFrame b
    | "fwrite" => Fn.fwrite.blockFrame b
    | "get_meta" => Fn.get_meta.blockFrame b
    | "locking_putc.constprop.0" => Fn.locking_putc_constprop_0.blockFrame b
    | "malloc" => Fn.malloc.blockFrame b
    | "matmul" => Fn.matmul.blockFrame b
    | "mbrtowc" => Fn.mbrtowc.blockFrame b
    | "mbsinit" => Fn.mbsinit.blockFrame b
    | "memchr" => Fn.memchr.blockFrame b
    | "memcpy" => Fn.memcpy.blockFrame b
    | "memset" => Fn.memset.blockFrame b
    | "nontrivial_free" => Fn.nontrivial_free.blockFrame b
    | "pad.part.0" => Fn.pad_part_0.blockFrame b
    | "pop_arg" => Fn.pop_arg.blockFrame b
    | "powf" => Fn.powf.blockFrame b
    | "printf" => Fn.printf.blockFrame b
    | "putchar" => Fn.putchar.blockFrame b
    | "qsort" => Fn.qsort.blockFrame b
    | "quantize" => Fn.quantize.blockFrame b
    | "realloc" => Fn.realloc.blockFrame b
    | "roundf" => Fn.roundf.blockFrame b
    | "sample.part.0" => Fn.sample_part_0.blockFrame b
    | "sample_topp" => Fn.sample_topp.blockFrame b
    | "scalbn" => Fn.scalbn.blockFrame b
    | "scanexp" => Fn.scanexp.blockFrame b
    | "sift" => Fn.sift.blockFrame b
    | "sincosf" => Fn.sincosf.blockFrame b
    | "sn_write" => Fn.sn_write.blockFrame b
    | "sprintf" => Fn.sprintf.blockFrame b
    | "sqrtf" => Fn.sqrtf.blockFrame b
    | "sscanf" => Fn.sscanf.blockFrame b
    | "strcmp" => Fn.strcmp.blockFrame b
    | "strcpy" => Fn.strcpy.blockFrame b
    | "strerror" => Fn.strerror.blockFrame b
    | "string_read" => Fn.string_read.blockFrame b
    | "strlen" => Fn.strlen.blockFrame b
    | "strnlen" => Fn.strnlen.blockFrame b
    | "trinkle" => Fn.trinkle.blockFrame b
    | "vfprintf" => Fn.vfprintf.blockFrame b
    | "vfscanf" => Fn.vfscanf.blockFrame b
    | "vsnprintf" => Fn.vsnprintf.blockFrame b
    | "vsprintf" => Fn.vsprintf.blockFrame b
    | "vsscanf" => Fn.vsscanf.blockFrame b
    | "wcrtomb" => Fn.wcrtomb.blockFrame b
    | "wctomb" => Fn.wctomb.blockFrame b
    | "wrapper_cmp" => Fn.wrapper_cmp.blockFrame b
    | _ => none
  let defaultDepth := match fn with
    | "__floatscan" => if b = 177 then 168 else 152
    | "decfloat" => if b = 151 then 8360 else 8344
    | "encode" => 88
    | "printf_core" => if b = 0 then 0 else if b = 1 then 48 else 328
    | _ => 0
  (frame.map BlockFrame.depth).getD defaultDepth

/-- Maximum static stack depth across all functions in `chat`'s closure
    (attained by `decfloat` at 8360; reachable max is `decfloat` at 8344;
    `printf_core` has fixed depth 328 on its 234 statically reachable blocks). -/
def chatMaxDepth : Nat := 8360

theorem chatMaxDepth_image : 0x401000 + chatMaxDepth + 8 ≤ 0x412056 := by decide

theorem chatNames_length : chatNames.length = 114 := rfl

theorem chatNoExitNames_length : chatNoExitNames.length = 105 := rfl

theorem chatNames_nodup : chatNames.Nodup := by decide +kernel

theorem chatNoExitNames_subset : ∀ f, f ∈ chatNoExitNames → f ∈ chatNames :=
  fun f hf => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    chatNoExitNames.all (fun g => decide (g ∈ chatNames)) = true) f hf)

/-- On every allocator symbol reached by `chat`, `chatDepth` agrees definitionally
    with `allocatorDepth`. -/
theorem chatDepth_eq_allocatorDepth {f : Sym} (h : f ∈ allocatorNames) (hc : f ∈ chatNames) (b : Nat) :
    chatDepth f b = allocatorDepth f b := by
  simp only [allocatorNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (exfalso; revert hc; decide +kernel)

end ProvableZdr.Llama2c.Certificates.ChatCode.Closure
