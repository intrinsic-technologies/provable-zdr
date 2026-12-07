import ProvableZdr.Llama2c.Certificates.FileReader.Registered
import ProvableZdr.Llama2c.Musl.Stdio.Interior
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowCompose
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FileCall
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Linux.Decode

/-! Complete 52-function file-reader union `Stdio.Interior.Closure` and
    scoped stdio-interior adapter for the `build_tokenizer` row.

    Pairs the registered 52-function (`832`-block, `fileMaxDepth = 248`)
    `FileReader.Registered.fileClosure : ClosureNames` with a verified
    `ClosureCertificate` (`fileClosureCert`) over all 52 symbols. Every
    interior PC avoids main's tokenizer back cut (`0x401220`), `exit`
    (`0x401040`), `calloc` (`0x406040`), and distinguishes `malloc`
    (`0x40639d`) and `free` (`0x406127`) from all other symbols.

    `tokScopedStdio_of_replyFacts` discharges the generic closure walk
    (`stdio_admitted_walk_of_contract`), `isEpilogue` (vacuously false),
    stack floor (from `TokFrame.layout.stackBase`), socket/zombie absence
    (from `TokFrame.kernel`), `GenericRankedReturn` (from `Walked.rankedReturn`),
    safety (from `PhysicalFacts.safe`), and the stop-boundary obligation
    (vacuously discharged by `fileClosureCert`'s `0x401220` exclusion),
    leaving only the per-call reply and invariant-preservation facts.
-/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.FileReader.Closure
open ProvableZdr.Llama2c.Certificates.FileReader.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- Every instruction in the 52-function file-reader union closure avoids
    main's tokenizer back cut (`0x401220`), `exit` (`0x401040`), `calloc`
    (`0x406040`), and outside `malloc`/`free` avoids their public entries. -/
def filePcOK (f : Sym) (pc : BitVec 64) : Bool :=
  pc != 0x401220 && pc != 0x401040 && pc != 0x406040 &&
    (f == "malloc" || pc != 0x40639d) &&
    (f == "free" || pc != 0x406127)

private structure FileCertChecked (f : Sym) (e : Entry KernelData) : Prop where
  edges : ∀ b body, e.func.blocks b = some body →
    ClosureCertificate.targets fileCount f body = true
  pc : ∀ i, filePcOK f (e.place.pc e.fn.code i) = true

private theorem fileCertChecked {f : Sym} {e : Entry KernelData}
    (past : ∀ b, fileCount f ≤ b → e.func.blocks b = none)
    (blocks : ∀ i : Fin (fileCount f),
      (e.func.blocks i.val).any (ClosureCertificate.targets fileCount f) = true)
    (offsets : (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
      (fun k => filePcOK f (e.place.base + BitVec.ofNat 64 k)) = true) :
    FileCertChecked f e := by
  constructor
  · intro b body found
    have lt : b < fileCount f := by
      apply Nat.lt_of_not_ge
      intro high
      rw [past b high] at found
      contradiction
    simpa only [found, Option.any_some] using blocks ⟨b, lt⟩
  · intro i
    exact List.all_eq_true.mp offsets _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))

private theorem fc___aio_close : FileCertChecked "__aio_close" ⟨Fn.__aio_close.fn, place___aio_close⟩ :=
  fileCertChecked (Fn.__aio_close.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___errno_location : FileCertChecked "__errno_location" ⟨Fn.__errno_location.fn, place___errno_location⟩ :=
  fileCertChecked (Fn.__errno_location.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___fdopen : FileCertChecked "__fdopen" ⟨Fn.__fdopen.fn, place___fdopen⟩ :=
  fileCertChecked (Fn.__fdopen.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___fmodeflags : FileCertChecked "__fmodeflags" ⟨Fn.__fmodeflags.fn, place___fmodeflags⟩ :=
  fileCertChecked (Fn.__fmodeflags.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___fseeko_unlocked : FileCertChecked "__fseeko_unlocked" ⟨Fn.__fseeko_unlocked.fn, place___fseeko_unlocked⟩ :=
  fileCertChecked (Fn.__fseeko_unlocked.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___ftello_unlocked : FileCertChecked "__ftello_unlocked" ⟨Fn.__ftello_unlocked.fn, place___ftello_unlocked⟩ :=
  fileCertChecked (Fn.__ftello_unlocked.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___libc_free : FileCertChecked "__libc_free" ⟨Fn.__libc_free.fn, place___libc_free⟩ :=
  fileCertChecked (Fn.__libc_free.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___libc_malloc_impl : FileCertChecked "__libc_malloc_impl" ⟨Fn.__libc_malloc_impl.fn, place___libc_malloc_impl⟩ :=
  fileCertChecked (Fn.__libc_malloc_impl.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___lock : FileCertChecked "__lock" ⟨Fn.__lock.fn, place___lock⟩ :=
  fileCertChecked (Fn.__lock.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___lockfile : FileCertChecked "__lockfile" ⟨Fn.__lockfile.fn, place___lockfile⟩ :=
  fileCertChecked (Fn.__lockfile.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___lseek : FileCertChecked "__lseek" ⟨Fn.__lseek.fn, place___lseek⟩ :=
  fileCertChecked (Fn.__lseek.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___malloc_alloc_meta : FileCertChecked "__malloc_alloc_meta" ⟨Fn.__malloc_alloc_meta.fn, place___malloc_alloc_meta⟩ :=
  fileCertChecked (Fn.__malloc_alloc_meta.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___mmap : FileCertChecked "__mmap" ⟨Fn.__mmap.fn, place___mmap⟩ :=
  fileCertChecked (Fn.__mmap.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___mprotect : FileCertChecked "__mprotect" ⟨Fn.__mprotect.fn, place___mprotect⟩ :=
  fileCertChecked (Fn.__mprotect.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___munmap : FileCertChecked "__munmap" ⟨Fn.__munmap.fn, place___munmap⟩ :=
  fileCertChecked (Fn.__munmap.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___ofl_add : FileCertChecked "__ofl_add" ⟨Fn.__ofl_add.fn, place___ofl_add⟩ :=
  fileCertChecked (Fn.__ofl_add.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___ofl_lock : FileCertChecked "__ofl_lock" ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ :=
  fileCertChecked (Fn.__ofl_lock.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___ofl_unlock : FileCertChecked "__ofl_unlock" ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ :=
  fileCertChecked (Fn.__ofl_unlock.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___stdio_close : FileCertChecked "__stdio_close" ⟨Fn.__stdio_close.fn, place___stdio_close⟩ :=
  fileCertChecked (Fn.__stdio_close.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___stdio_read : FileCertChecked "__stdio_read" ⟨Fn.__stdio_read.fn, place___stdio_read⟩ :=
  fileCertChecked (Fn.__stdio_read.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___stdio_seek : FileCertChecked "__stdio_seek" ⟨Fn.__stdio_seek.fn, place___stdio_seek⟩ :=
  fileCertChecked (Fn.__stdio_seek.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___stdio_write : FileCertChecked "__stdio_write" ⟨Fn.__stdio_write.fn, place___stdio_write⟩ :=
  fileCertChecked (Fn.__stdio_write.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___stdout_write : FileCertChecked "__stdout_write" ⟨Fn.__stdout_write.fn, place___stdout_write⟩ :=
  fileCertChecked (Fn.__stdout_write.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___strchrnul : FileCertChecked "__strchrnul" ⟨Fn.__strchrnul.fn, place___strchrnul⟩ :=
  fileCertChecked (Fn.__strchrnul.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___syscall_cp : FileCertChecked "__syscall_cp" ⟨Fn.__syscall_cp.fn, place___syscall_cp⟩ :=
  fileCertChecked (Fn.__syscall_cp.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___syscall_cp_c : FileCertChecked "__syscall_cp_c" ⟨Fn.__syscall_cp_c.fn, place___syscall_cp_c⟩ :=
  fileCertChecked (Fn.__syscall_cp_c.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___syscall_ret : FileCertChecked "__syscall_ret" ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩ :=
  fileCertChecked (Fn.__syscall_ret.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___toread : FileCertChecked "__toread" ⟨Fn.__toread.fn, place___toread⟩ :=
  fileCertChecked (Fn.__toread.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___unlist_locked_file : FileCertChecked "__unlist_locked_file" ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩ :=
  fileCertChecked (Fn.__unlist_locked_file.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___unlock : FileCertChecked "__unlock" ⟨Fn.__unlock.fn, place___unlock⟩ :=
  fileCertChecked (Fn.__unlock.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___unlockfile : FileCertChecked "__unlockfile" ⟨Fn.__unlockfile.fn, place___unlockfile⟩ :=
  fileCertChecked (Fn.__unlockfile.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc___vm_wait : FileCertChecked "__vm_wait" ⟨Fn.__vm_wait.fn, place___vm_wait⟩ :=
  fileCertChecked (Fn.__vm_wait.blocks_past _) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem fc_alloc_slot : FileCertChecked "alloc_slot" ⟨Fn.alloc_slot.fn, place_alloc_slot⟩ :=
  fileCertChecked (Fn.alloc_slot.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_close : FileCertChecked "close" ⟨Fn.close.fn, place_close⟩ :=
  fileCertChecked (Fn.close.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_fclose : FileCertChecked "fclose" ⟨Fn.fclose.fn, place_fclose⟩ :=
  fileCertChecked (Fn.fclose.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_fflush : FileCertChecked "fflush" ⟨Fn.fflush.fn, place_fflush⟩ :=
  fileCertChecked (Fn.fflush.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_fopen : FileCertChecked "fopen" ⟨Fn.fopen.fn, place_fopen⟩ :=
  fileCertChecked (Fn.fopen.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_fread : FileCertChecked "fread" ⟨Fn.fread.fn, place_fread⟩ :=
  fileCertChecked (Fn.fread.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_free : FileCertChecked "free" ⟨Fn.free.fn, place_free⟩ :=
  fileCertChecked (Fn.free.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_fseek : FileCertChecked "fseek" ⟨Fn.fseek.fn, place_fseek⟩ :=
  fileCertChecked (Fn.fseek.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_ftell : FileCertChecked "ftell" ⟨Fn.ftell.fn, place_ftell⟩ :=
  fileCertChecked (Fn.ftell.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_get_meta : FileCertChecked "get_meta" ⟨Fn.get_meta.fn, place_get_meta⟩ :=
  fileCertChecked (Fn.get_meta.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_malloc : FileCertChecked "malloc" ⟨Fn.malloc.fn, place_malloc⟩ :=
  fileCertChecked (Fn.malloc.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_memchr : FileCertChecked "memchr" ⟨Fn.memchr.fn, place_memchr⟩ :=
  fileCertChecked (Fn.memchr.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_memcpy : FileCertChecked "memcpy" ⟨Fn.memcpy.fn, place_memcpy⟩ :=
  fileCertChecked (Fn.memcpy.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_memset : FileCertChecked "memset" ⟨Fn.memset.fn, place_memset⟩ :=
  fileCertChecked (Fn.memset.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_nontrivial_free : FileCertChecked "nontrivial_free" ⟨Fn.nontrivial_free.fn, place_nontrivial_free⟩ :=
  fileCertChecked (Fn.nontrivial_free.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_open : FileCertChecked "open" ⟨Fn.open_.fn, place_open_⟩ :=
  fileCertChecked (Fn.open_.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_sn_write : FileCertChecked "sn_write" ⟨Fn.sn_write.fn, place_sn_write⟩ :=
  fileCertChecked (Fn.sn_write.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_strchr : FileCertChecked "strchr" ⟨Fn.strchr.fn, place_strchr⟩ :=
  fileCertChecked (Fn.strchr.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_string_read : FileCertChecked "string_read" ⟨Fn.string_read.fn, place_string_read⟩ :=
  fileCertChecked (Fn.string_read.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem fc_strlen : FileCertChecked "strlen" ⟨Fn.strlen.fn, place_strlen⟩ :=
  fileCertChecked (Fn.strlen.blocks_past _) (by decide +kernel) (by decide +kernel)

local macro "linked_fc" name:str proof:ident : tactic => `(tactic|
  exact ⟨_, Image.ofList_entry (code := code) namesNodup
    (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $name)) rfl, $proof⟩)

set_option maxHeartbeats 12000000 in
private theorem fileCertRegistered {f : Sym} (mem : 0 < fileCount f) :
    ∃ e, image.entry f = some e ∧ FileCertChecked f e := by
  by_cases h : f = "__aio_close"; · subst f; linked_fc "__aio_close" fc___aio_close
  by_cases h : f = "__errno_location"; · subst f; linked_fc "__errno_location" fc___errno_location
  by_cases h : f = "__fdopen"; · subst f; linked_fc "__fdopen" fc___fdopen
  by_cases h : f = "__fmodeflags"; · subst f; linked_fc "__fmodeflags" fc___fmodeflags
  by_cases h : f = "__fseeko_unlocked"; · subst f; linked_fc "__fseeko_unlocked" fc___fseeko_unlocked
  by_cases h : f = "__ftello_unlocked"; · subst f; linked_fc "__ftello_unlocked" fc___ftello_unlocked
  by_cases h : f = "__libc_free"; · subst f; linked_fc "__libc_free" fc___libc_free
  by_cases h : f = "__libc_malloc_impl"; · subst f; linked_fc "__libc_malloc_impl" fc___libc_malloc_impl
  by_cases h : f = "__lock"; · subst f; linked_fc "__lock" fc___lock
  by_cases h : f = "__lockfile"; · subst f; linked_fc "__lockfile" fc___lockfile
  by_cases h : f = "__lseek"; · subst f; linked_fc "__lseek" fc___lseek
  by_cases h : f = "__malloc_alloc_meta"; · subst f; linked_fc "__malloc_alloc_meta" fc___malloc_alloc_meta
  by_cases h : f = "__mmap"; · subst f; linked_fc "__mmap" fc___mmap
  by_cases h : f = "__mprotect"; · subst f; linked_fc "__mprotect" fc___mprotect
  by_cases h : f = "__munmap"; · subst f; linked_fc "__munmap" fc___munmap
  by_cases h : f = "__ofl_add"; · subst f; linked_fc "__ofl_add" fc___ofl_add
  by_cases h : f = "__ofl_lock"; · subst f; linked_fc "__ofl_lock" fc___ofl_lock
  by_cases h : f = "__ofl_unlock"; · subst f; linked_fc "__ofl_unlock" fc___ofl_unlock
  by_cases h : f = "__stdio_close"; · subst f; linked_fc "__stdio_close" fc___stdio_close
  by_cases h : f = "__stdio_read"; · subst f; linked_fc "__stdio_read" fc___stdio_read
  by_cases h : f = "__stdio_seek"; · subst f; linked_fc "__stdio_seek" fc___stdio_seek
  by_cases h : f = "__stdio_write"; · subst f; linked_fc "__stdio_write" fc___stdio_write
  by_cases h : f = "__stdout_write"; · subst f; linked_fc "__stdout_write" fc___stdout_write
  by_cases h : f = "__strchrnul"; · subst f; linked_fc "__strchrnul" fc___strchrnul
  by_cases h : f = "__syscall_cp"; · subst f; linked_fc "__syscall_cp" fc___syscall_cp
  by_cases h : f = "__syscall_cp_c"; · subst f; linked_fc "__syscall_cp_c" fc___syscall_cp_c
  by_cases h : f = "__syscall_ret"; · subst f; linked_fc "__syscall_ret" fc___syscall_ret
  by_cases h : f = "__toread"; · subst f; linked_fc "__toread" fc___toread
  by_cases h : f = "__unlist_locked_file"; · subst f; linked_fc "__unlist_locked_file" fc___unlist_locked_file
  by_cases h : f = "__unlock"; · subst f; linked_fc "__unlock" fc___unlock
  by_cases h : f = "__unlockfile"; · subst f; linked_fc "__unlockfile" fc___unlockfile
  by_cases h : f = "__vm_wait"; · subst f; linked_fc "__vm_wait" fc___vm_wait
  by_cases h : f = "alloc_slot"; · subst f; linked_fc "alloc_slot" fc_alloc_slot
  by_cases h : f = "close"; · subst f; linked_fc "close" fc_close
  by_cases h : f = "fclose"; · subst f; linked_fc "fclose" fc_fclose
  by_cases h : f = "fflush"; · subst f; linked_fc "fflush" fc_fflush
  by_cases h : f = "fopen"; · subst f; linked_fc "fopen" fc_fopen
  by_cases h : f = "fread"; · subst f; linked_fc "fread" fc_fread
  by_cases h : f = "free"; · subst f; linked_fc "free" fc_free
  by_cases h : f = "fseek"; · subst f; linked_fc "fseek" fc_fseek
  by_cases h : f = "ftell"; · subst f; linked_fc "ftell" fc_ftell
  by_cases h : f = "get_meta"; · subst f; linked_fc "get_meta" fc_get_meta
  by_cases h : f = "malloc"; · subst f; linked_fc "malloc" fc_malloc
  by_cases h : f = "memchr"; · subst f; linked_fc "memchr" fc_memchr
  by_cases h : f = "memcpy"; · subst f; linked_fc "memcpy" fc_memcpy
  by_cases h : f = "memset"; · subst f; linked_fc "memset" fc_memset
  by_cases h : f = "nontrivial_free"; · subst f; linked_fc "nontrivial_free" fc_nontrivial_free
  by_cases h : f = "open"; · subst f; linked_fc "open" fc_open
  by_cases h : f = "sn_write"; · subst f; linked_fc "sn_write" fc_sn_write
  by_cases h : f = "strchr"; · subst f; linked_fc "strchr" fc_strchr
  by_cases h : f = "string_read"; · subst f; linked_fc "string_read" fc_string_read
  by_cases h : f = "strlen"; · subst f; linked_fc "strlen" fc_strlen
  simp_all [fileCount]

/-- Verified `ClosureCertificate` for all 52 functions (`832` blocks) of the
    file-reader union closure (`fopen`, `fread`, `fclose`, `fseek`, `ftell`,
    `open`, `close`, `__mmap`, `__munmap`, and all transitive callees). -/
def fileClosureCert : ClosureCertificate where
  count := fileCount
  userPC f pc := filePcOK f pc = true
  blocks mem found b body hb := by
    obtain ⟨e, eq, check⟩ := fileCertRegistered mem
    cases Option.some.inj (eq.symm.trans found)
    exact check.edges b body hb
  addresses mem found i := by
    obtain ⟨e, eq, check⟩ := fileCertRegistered mem
    cases Option.some.inj (eq.symm.trans found)
    exact check.pc i

theorem fileMember_pos : ∀ f, fileMember f → 0 < fileCount f := by
  intro f hf
  have h : fileClosureNames.all (fun g => decide (0 < fileCount g)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

/-- Complete 52-function `Musl.Stdio.Interior.Closure` pairing the registered
    `Certificates.FileReader.Registered.fileClosure` with `fileClosureCert`. -/
noncomputable def tokFileClosure : Musl.Stdio.Interior.Closure where
  names := ProvableZdr.Llama2c.Certificates.FileReader.Registered.fileClosure
  certificate := fileClosureCert
  certificateMember := fileMember_pos

theorem tokFileClosure_mem_fopen : "fopen" ∈ tokFileClosure.names.names := by decide
theorem tokFileClosure_mem_fread : "fread" ∈ tokFileClosure.names.names := by decide
theorem tokFileClosure_mem_fclose : "fclose" ∈ tokFileClosure.names.names := by decide

/-- Every user PC admitted by `fileClosureCert` avoids main's tokenizer back cut `0x401220`. -/
theorem filePcOK_ne_tokBack {f : Sym} {pc : BitVec 64} (h : filePcOK f pc = true) :
    pc ≠ 0x401220 := by
  simp only [filePcOK, Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1.1.1

/-- No interior state of a `tokFileClosure` walk can satisfy `TokStop l entry`. -/
theorem tokFileClosure_notStop {l entry ds x outer p y}
    (walk : Walked tokFileClosure l ds x outer)
    (inside : AllocatorInterior l instrs ds x outer (ds ++ p) y) :
    ¬ TokStop l entry y.machine := by
  intro done_
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  cases loc : walk.location inside with
  | user run _ =>
    have hpc := (walk.interiorPC inside).2 run
    rw [inside.physical.2] at hpc
    exact filePcOK_ne_tokBack hpc rip
  | pending _ _ _ kpc =>
    have hk : (Machine.ThreadContext.capture y.machine).RIP = Machine.syscallEntry := kpc
    rw [rip] at hk
    exact absurd hk (by decide)

/-- Stack floor required by `stdio_admitted_walk_of_contract tokFileClosure`
    (`0x401000 + 248 + 8 = 0x401100`), discharged directly from `TokFrame`. -/
theorem tokFrame80_stackFloor {l entry H₀ ds J s}
    (frame : TokFrame l entry H₀ ds J s 80) :
    0x401000 + tokFileClosure.names.maxDepth + 8 ≤ (reg s .rsp).toNat := by
  have w := frame.heap.window
  have low := w.low
  have floor := frame.layout.stackBase
  have rspEq : reg s .rsp = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
    rw [frame.rsp]; bv_omega
  have at1056 : (reg s .rsp).toNat = (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 1056 := by
    rw [rspEq]; exact w.at_ (k := 1056) (by decide)
  change 0x401000 + 248 + 8 ≤ (reg s .rsp).toNat
  omega

/-- The scoped stdio-interior predicate for any registered closure `C` on the
    tokenizer row (aligned with `FileCall.tokFrameAt` and `FrontInterfaces`). -/
abbrev TokScopedStdioFor (C : Musl.Stdio.Interior.Closure) (readCase : Prop)
    (l : Launch) (entry : List Decision) (H₀ : HeapState) (budget : Nat) : Prop :=
  Musl.Stdio.Interior.ScopedStdioInterior C (Calls.AllocatorReplies.PhysicalFacts l) readCase
    l entry H₀ .tokenizerBack (TokStop l entry) budget (tokFrameAt l)

/-- The canonical scoped stdio-interior predicate on the 52-function `tokFileClosure`. -/
abbrev TokScopedStdio (readCase : Prop)
    (l : Launch) (entry : List Decision) (H₀ : HeapState) (budget : Nat) : Prop :=
  TokScopedStdioFor tokFileClosure readCase l entry H₀ budget

/-- The exact remaining per-call reply and interior-invariant obligations once
    the generic closure walk (`stdio_admitted_walk_of_contract tokFileClosure`),
    epilogue vacuity (`isEpilogue = False`), stack floor (`tokFrame80_stackFloor`),
    socket/zombie absence (`TokFrame.kernel`), safety (`PhysicalFacts.safe`),
    and stop-boundary vacuity (`tokFileClosure_notStop`) are all discharged. -/
structure TokFileReplyFacts (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (budget : Nat) : Prop where
  admitCall : ∀ {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs}
    {ds : List Decision} {J : HeapState} {x : State image} {t : Thread KernelData}
    {outer : List (Frame KernelData)},
    f ∈ tokFileClosure.names.names → SatisfiesCalls image f S →
    S.pre c v x.machine.external →
    (∀ u rs, ¬ S.exit c l.tid u rs) →
    Thread.enterFn image f v x.machine.external outer = some t →
    (Ladder.trace P l.initial ds).ending = .exhausted →
    atPrefix l ds = x.machine → Agrees instrs.lifting x →
    Running x l.tid t → OnlyTask x.machine l.tid →
    tokFrameAt l entry H₀ ds x → HeapAt l ds J →
    Calls.AllocatorReplies.PhysicalFacts l x.machine →
    (∀ {n acc y z g site cont stk regs answers u},
      Agrees instrs.lifting y → PendingCall y l.tid g site cont stk regs →
      CallFacts y.machine.external →
      (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c outer l.tid genericRecordReply []) n
        (acc ++ genericRecordReply y.machine (.reply answers)) u →
      rsp z.machine = rsp y.machine ∧ CallFacts z.machine.external) ∧
    GenericRankedReturn l ds x outer S c ∧
    ∃ (Inv : List Decision → State image → Prop),
      Inv [] x ∧
      (∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
        Inv p y → ¬ TokStop l entry y.machine →
        (linuxUserVM image instrs.knows).step y d = .next z [] → Inv (p ++ [d]) z) ∧
      (∀ {p y}, Inv p y → Calls.AllocatorReplies.PhysicalFacts l y.machine) ∧
      (∀ {p y}, Inv p y → KernelFacts l y.machine) ∧
      (∀ {p y}, Inv p y → CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p)) ∧
      (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
        ¬ TokStop l entry y.machine → PipeRow l y.machine) ∧
      (∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
        Inv p y → ¬ TokStop l entry y.machine → ¬ PipeReplyAt l y.machine d →
        (linuxUserVM image instrs.knows).step y d = .next z [] → Observed l y.machine d) ∧
      (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
        ¬ TokStop l entry y.machine → SiteFacts l (ds ++ p)) ∧
      (∀ {p y d}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
        External d → Engine.step P y.machine d = .reject ∨
        ∃ file answers z, d = .trigger file answers ∧
          (linuxUserVM image instrs.knows).step y d = .next z [] ∧
          ExpiryContinuation l (TokStop l entry) z.machine budget) ∧
      (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
        ¬ TokStop l entry y.machine → PendingReadOpen y.machine l.tid) ∧
      (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
        ¬ TokStop l entry y.machine → PendingCallAllowed y.machine l.tid)

/-- Discharge `TokScopedStdio False` on `tokFileClosure` from per-call reply
    facts via `scopedStdioInterior_of_walk` and
    `stdio_admitted_walk_mayFault tokFileClosure`. -/
theorem tokScopedStdio_of_replyFacts {l entry H₀ budget}
    (facts : TokFileReplyFacts l entry H₀ budget) :
    TokScopedStdio False l entry H₀ budget := by
  apply scopedStdioInterior_of_walk
  intro f S c v ds J x t outer mem contract pre noExit enter ex at_ ag run only frameAt heap phys
  obtain ⟨replyOk, ranked, Inv, initInv, stepInv, invPhys, invKern,
    invRec, pipes, obsOther, interior, expiry, reads, calls⟩ :=
    facts.admitCall mem contract pre noExit enter ex at_ ag run only frameAt heap phys
  obtain ⟨_, _, frame⟩ := frameAt
  have floor := tokFrame80_stackFloor frame
  have sockets : ∀ id, x.machine.external.socket? id = none := frame.kernel.socketAbsent
  have zombies : NoExternalZombie x.machine.external := by
    obtain ⟨_, _, staged, _, _⟩ := frame.kernel.staged
    exact staged.zombies
  have walk : Walked tokFileClosure l ds x outer :=
    stdio_admitted_walk_mayFault tokFileClosure mem contract pre frame.heap.sys.ready.quiet frame.kernel.noKvm noExit
      (fun h => by cases h) (fun _ _ _ _ => EpilogueFpAt.vacuous (fun _ _ _ _ => id))
      replyOk enter ag run only floor sockets zombies
  refine ⟨walk, ranked.toLogged, Inv, initInv, stepInv, invPhys, invKern,
    (fun h => False.elim h), (fun _ hInv => invRec hInv),
    (fun _ hInv => (invPhys hInv).safe), pipes, obsOther, interior,
    (fun inside _ done_ => (tokFileClosure_notStop walk inside done_).elim), expiry, reads, calls⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
