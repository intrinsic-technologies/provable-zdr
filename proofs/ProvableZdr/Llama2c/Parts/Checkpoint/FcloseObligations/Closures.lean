import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
import ProvableZdr.Llama2c.Certificates.FileReader.Restrict
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts

/-! # Exact sub-closures for `fopen` (23 fns) and `fclose` (25 fns)

Restricts the 52-function `fileRegistered_all` to the exact minimal
transitive closures of `fopen` (23 functions) and `fclose` (25 functions):
- `fopenClosure`: excludes `free`, `calloc`, `exit`, `Cut.weights.pc`, and
  only reaches `0x40639d` (`malloc`) inside `"malloc"`.
- `fcloseClosure`: excludes `malloc`, `calloc`, `exit`, and `Cut.weights.pc`,
  discharging `SiteFacts` (`interior`) and `¬ Here carry l .weights` (`notStop`)
  immediately for every interior state of `fclose`.

Also exports unconditional `Walked`, `GenericRankedReturnLogged`, and the
trace-retaining `fcloseTraceSpec` / `fcloseTraceRankedReturn` so reply steps
inside `fclose` directly carry `HeapReply` (in addition to `Fclose.Timer.Closed`).
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
open ProvableZdr.Llama2c.Certificates.FileReader.Closure (fileDepth fileMaxDepth fileMaxDepth_image)
open ProvableZdr.Llama2c.Certificates.FileReader.Registered (fileRegistered_all)
open ProvableZdr.Llama2c.Certificates.FileReader.Restrict

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ## 1. 23-function `fopenClosure` -/

def fopenClosureNames : List Sym := [
  "__errno_location",
  "__fdopen",
  "__fmodeflags",
  "__libc_malloc_impl",
  "__lock",
  "__malloc_alloc_meta",
  "__mmap",
  "__mprotect",
  "__munmap",
  "__ofl_add",
  "__ofl_lock",
  "__ofl_unlock",
  "__strchrnul",
  "__syscall_ret",
  "__unlock",
  "__vm_wait",
  "alloc_slot",
  "fopen",
  "malloc",
  "memcpy",
  "memset",
  "strchr",
  "strlen"
]

def fopenMember (f : Sym) : Prop := f ∈ fopenClosureNames

def fopenCount : Sym → Nat
  | "__errno_location" => 1
  | "__fdopen" => 32
  | "__fmodeflags" => 10
  | "__libc_malloc_impl" => 72
  | "__lock" => 20
  | "__malloc_alloc_meta" => 47
  | "__mmap" => 16
  | "__mprotect" => 4
  | "__munmap" => 5
  | "__ofl_add" => 5
  | "__ofl_lock" => 2
  | "__ofl_unlock" => 1
  | "__strchrnul" => 15
  | "__syscall_ret" => 4
  | "__unlock" => 9
  | "__vm_wait" => 1
  | "alloc_slot" => 137
  | "fopen" => 19
  | "malloc" => 1
  | "memcpy" => 8
  | "memset" => 14
  | "strchr" => 2
  | "strlen" => 12
  | _ => 0

theorem fopenCount_pos_iff (f : Sym) : 0 < fopenCount f ↔ fopenMember f := by
  unfold fopenCount
  split <;> simp_all [fopenMember, fopenClosureNames]

private def inFopen (g : Sym) : Bool := 0 < fopenCount g

private theorem inFopen_sound (g : Sym) (h : inFopen g = true) : fopenMember g :=
  (fopenCount_pos_iff g).mp (of_decide_eq_true h)

local macro "restrict_fopen_sym" sym:str fn:ident place:ident past:ident nb:num : tactic => `(tactic|
  (refine registeredFor_restrict (Nat.le_refl _) (fun _ => rfl)
     (callsClosed_entry_of_check
       (e₀ := ⟨$fn, $place⟩)
       (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
         (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
       inFopen_sound
       ($past $place)
       (by kernel_rfl : callsClosedCheck (Entry.func (⟨$fn, $place⟩ : Entry KernelData)) inFopen $nb = true))
     (fileRegistered_all $sym (by decide +kernel))))

theorem fopenRegistered :
    ∀ f, fopenMember f → RegisteredFor fileDepth fileMaxDepth fopenMember f := by
  intro f hf
  simp only [fopenMember, fopenClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · restrict_fopen_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1
  · restrict_fopen_sym "__fdopen" Fn.__fdopen.fn place___fdopen Fn.__fdopen.blocks_past 32
  · restrict_fopen_sym "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags Fn.__fmodeflags.blocks_past 10
  · restrict_fopen_sym "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl Fn.__libc_malloc_impl.blocks_past 72
  · restrict_fopen_sym "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past 20
  · restrict_fopen_sym "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta Fn.__malloc_alloc_meta.blocks_past 47
  · restrict_fopen_sym "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.blocks_past 16
  · restrict_fopen_sym "__mprotect" Fn.__mprotect.fn place___mprotect Fn.__mprotect.blocks_past 4
  · restrict_fopen_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past 5
  · restrict_fopen_sym "__ofl_add" Fn.__ofl_add.fn place___ofl_add Fn.__ofl_add.blocks_past 5
  · restrict_fopen_sym "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past 2
  · restrict_fopen_sym "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past 1
  · restrict_fopen_sym "__strchrnul" Fn.__strchrnul.fn place___strchrnul Fn.__strchrnul.blocks_past 15
  · restrict_fopen_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4
  · restrict_fopen_sym "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past 9
  · restrict_fopen_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past 1
  · restrict_fopen_sym "alloc_slot" Fn.alloc_slot.fn place_alloc_slot Fn.alloc_slot.blocks_past 137
  · restrict_fopen_sym "fopen" Fn.fopen.fn place_fopen Fn.fopen.blocks_past 19
  · restrict_fopen_sym "malloc" Fn.malloc.fn place_malloc Fn.malloc.blocks_past 1
  · restrict_fopen_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past 8
  · restrict_fopen_sym "memset" Fn.memset.fn place_memset Fn.memset.blocks_past 14
  · restrict_fopen_sym "strchr" Fn.strchr.fn place_strchr Fn.strchr.blocks_past 2
  · restrict_fopen_sym "strlen" Fn.strlen.fn place_strlen Fn.strlen.blocks_past 12

def fopenUserPC (f : Sym) (pc : BitVec 64) : Prop :=
  pc ≠ 0x406040 ∧ pc ≠ 0x406127 ∧ pc ≠ 0x401040 ∧ pc ≠ Cut.weights.pc ∧
    (f ≠ "malloc" → pc ≠ 0x40639d)

private def fopenPcOK (f : Sym) (pc : BitVec 64) : Bool :=
  pc != 0x406040 && pc != 0x406127 && pc != 0x401040 && pc != Cut.weights.pc &&
    (f == "malloc" || pc != 0x40639d)

private theorem fopenUserPC_of_ok {f : Sym} {pc : BitVec 64} (h : fopenPcOK f pc = true) :
    fopenUserPC f pc := by
  simp only [fopenPcOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro hne
  rcases h5 with rfl | hne'
  · exact (hne rfl).elim
  · exact hne'

private def fopenOffsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => fopenPcOK e.fn.name (e.place.base + BitVec.ofNat 64 k))

private theorem fopenOffsetsChecked :
    entries.all (fun e => fopenCount e.fn.name == 0 || fopenOffsetsOK e) = true := by
  decide +kernel

private theorem blocksOfChecked {count : Sym → Nat} {f : Sym} {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, count f ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin (count f),
      (e₀.func.blocks i.val).any (ClosureCertificate.targets count f) = true) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, e.func.blocks b = some body →
        ClosureCertificate.targets count f body = true := by
  intro e found b body hb
  cases Option.some.inj (found.symm.trans lookup)
  have hlt : b < count f := by
    apply Nat.lt_of_not_ge
    intro hge
    rw [past b hge] at hb
    contradiction
  simpa only [hb, Option.any_some] using checked ⟨b, hlt⟩

local macro "check_fopen_sym" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact blocksOfChecked (count := fopenCount)
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place)
    (by decide +kernel))

private theorem fopenBlocks_closed :
    ∀ {f e}, 0 < fopenCount f → image.entry f = some e →
      ∀ b body, e.func.blocks b = some body →
        ClosureCertificate.targets fopenCount f body = true := by
  intro f e hpos
  have hmem : f ∈ fopenClosureNames := (fopenCount_pos_iff f).mp hpos
  simp only [fopenClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · check_fopen_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · check_fopen_sym "__fdopen" Fn.__fdopen.fn place___fdopen Fn.__fdopen.blocks_past
  · check_fopen_sym "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags Fn.__fmodeflags.blocks_past
  · check_fopen_sym "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl Fn.__libc_malloc_impl.blocks_past
  · check_fopen_sym "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past
  · check_fopen_sym "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta Fn.__malloc_alloc_meta.blocks_past
  · check_fopen_sym "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.blocks_past
  · check_fopen_sym "__mprotect" Fn.__mprotect.fn place___mprotect Fn.__mprotect.blocks_past
  · check_fopen_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past
  · check_fopen_sym "__ofl_add" Fn.__ofl_add.fn place___ofl_add Fn.__ofl_add.blocks_past
  · check_fopen_sym "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past
  · check_fopen_sym "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past
  · check_fopen_sym "__strchrnul" Fn.__strchrnul.fn place___strchrnul Fn.__strchrnul.blocks_past
  · check_fopen_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
  · check_fopen_sym "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past
  · check_fopen_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past
  · check_fopen_sym "alloc_slot" Fn.alloc_slot.fn place_alloc_slot Fn.alloc_slot.blocks_past
  · check_fopen_sym "fopen" Fn.fopen.fn place_fopen Fn.fopen.blocks_past
  · check_fopen_sym "malloc" Fn.malloc.fn place_malloc Fn.malloc.blocks_past
  · check_fopen_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
  · check_fopen_sym "memset" Fn.memset.fn place_memset Fn.memset.blocks_past
  · check_fopen_sym "strchr" Fn.strchr.fn place_strchr Fn.strchr.blocks_past
  · check_fopen_sym "strlen" Fn.strlen.fn place_strlen Fn.strlen.blocks_past

def fopenCertificate : ClosureCertificate where
  count := fopenCount
  userPC := fopenUserPC
  blocks := fopenBlocks_closed
  addresses := by
    intro f e member found i
    obtain ⟨registered, name⟩ := Image.ofList_entry_eq_some found
    have ok := List.all_eq_true.mp fopenOffsetsChecked _ registered
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with zero | yes
    · exfalso; rw [name] at zero; omega
    · have hok := List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))
      rw [name] at hok
      exact fopenUserPC_of_ok hok

noncomputable def fopenClosure : Interior.Closure where
  names :=
    { names := fopenClosureNames
      member := fopenMember
      names_mem := fun _ => Iff.rfl
      depthAt := fileDepth
      maxDepth := fileMaxDepth
      maxDepthImage := fileMaxDepth_image
      registered := fopenRegistered }
  certificate := fopenCertificate
  certificateMember := fun f hf => (fopenCount_pos_iff f).mpr hf

theorem fopen_mem_fopenClosure : "fopen" ∈ fopenClosure.names.names := by decide +kernel

theorem fopenClosure_noEp :
    ∀ f b fpOff fpDelta, ¬ fopenClosure.names.isEpilogue f b fpOff fpDelta :=
  fun _ _ _ _ h => h

/-! ## 2. 25-function `fcloseClosure` -/

def fcloseClosureNames : List Sym := [
  "__aio_close",
  "__errno_location",
  "__libc_free",
  "__lock",
  "__lockfile",
  "__lseek",
  "__munmap",
  "__ofl_lock",
  "__ofl_unlock",
  "__stdio_close",
  "__stdio_seek",
  "__stdio_write",
  "__stdout_write",
  "__syscall_ret",
  "__unlist_locked_file",
  "__unlock",
  "__unlockfile",
  "__vm_wait",
  "fclose",
  "fflush",
  "free",
  "get_meta",
  "memcpy",
  "nontrivial_free",
  "sn_write"
]

def fcloseMember (f : Sym) : Prop := f ∈ fcloseClosureNames

def fcloseCount : Sym → Nat
  | "__aio_close" => 1
  | "__errno_location" => 1
  | "__libc_free" => 39
  | "__lock" => 20
  | "__lockfile" => 15
  | "__lseek" => 3
  | "__munmap" => 5
  | "__ofl_lock" => 2
  | "__ofl_unlock" => 1
  | "__stdio_close" => 5
  | "__stdio_seek" => 1
  | "__stdio_write" => 17
  | "__stdout_write" => 7
  | "__syscall_ret" => 4
  | "__unlist_locked_file" => 1
  | "__unlock" => 9
  | "__unlockfile" => 8
  | "__vm_wait" => 1
  | "fclose" => 24
  | "fflush" => 40
  | "free" => 1
  | "get_meta" => 28
  | "memcpy" => 8
  | "nontrivial_free" => 68
  | "sn_write" => 8
  | _ => 0

theorem fcloseCount_pos_iff (f : Sym) : 0 < fcloseCount f ↔ fcloseMember f := by
  unfold fcloseCount
  split <;> simp_all [fcloseMember, fcloseClosureNames]

private def inFclose (g : Sym) : Bool := 0 < fcloseCount g

private theorem inFclose_sound (g : Sym) (h : inFclose g = true) : fcloseMember g :=
  (fcloseCount_pos_iff g).mp (of_decide_eq_true h)

local macro "restrict_fclose_sym" sym:str fn:ident place:ident past:ident nb:num : tactic => `(tactic|
  (refine registeredFor_restrict (Nat.le_refl _) (fun _ => rfl)
     (callsClosed_entry_of_check
       (e₀ := ⟨$fn, $place⟩)
       (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
         (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
       inFclose_sound
       ($past $place)
       (by kernel_rfl : callsClosedCheck (Entry.func (⟨$fn, $place⟩ : Entry KernelData)) inFclose $nb = true))
     (fileRegistered_all $sym (by decide +kernel))))

theorem fcloseRegistered :
    ∀ f, fcloseMember f → RegisteredFor fileDepth fileMaxDepth fcloseMember f := by
  intro f hf
  simp only [fcloseMember, fcloseClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · restrict_fclose_sym "__aio_close" Fn.__aio_close.fn place___aio_close Fn.__aio_close.blocks_past 1
  · restrict_fclose_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1
  · restrict_fclose_sym "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.blocks_past 39
  · restrict_fclose_sym "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past 20
  · restrict_fclose_sym "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past 15
  · restrict_fclose_sym "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past 3
  · restrict_fclose_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past 5
  · restrict_fclose_sym "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past 2
  · restrict_fclose_sym "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past 1
  · restrict_fclose_sym "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.blocks_past 5
  · restrict_fclose_sym "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past 1
  · restrict_fclose_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past 17
  · restrict_fclose_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past 7
  · restrict_fclose_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4
  · restrict_fclose_sym "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file Fn.__unlist_locked_file.blocks_past 1
  · restrict_fclose_sym "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past 9
  · restrict_fclose_sym "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past 8
  · restrict_fclose_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past 1
  · restrict_fclose_sym "fclose" Fn.fclose.fn place_fclose Fn.fclose.blocks_past 24
  · restrict_fclose_sym "fflush" Fn.fflush.fn place_fflush Fn.fflush.blocks_past 40
  · restrict_fclose_sym "free" Fn.free.fn place_free Fn.free.blocks_past 1
  · restrict_fclose_sym "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.blocks_past 28
  · restrict_fclose_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past 8
  · restrict_fclose_sym "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.blocks_past 68
  · restrict_fclose_sym "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past 8

def fcloseUserPC (f : Sym) (pc : BitVec 64) : Prop :=
  pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x401040 ∧ pc ≠ Cut.weights.pc ∧
    (f ≠ "free" → pc ≠ 0x406127)

private def fclosePcOK (f : Sym) (pc : BitVec 64) : Bool :=
  pc != 0x40639d && pc != 0x406040 && pc != 0x401040 && pc != Cut.weights.pc &&
    (f == "free" || pc != 0x406127)

private theorem fcloseUserPC_of_ok {f : Sym} {pc : BitVec 64} (h : fclosePcOK f pc = true) :
    fcloseUserPC f pc := by
  simp only [fclosePcOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro hne
  rcases h5 with rfl | hne'
  · exact (hne rfl).elim
  · exact hne'

private def fcloseOffsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => fclosePcOK e.fn.name (e.place.base + BitVec.ofNat 64 k))

private theorem fcloseOffsetsChecked :
    entries.all (fun e => fcloseCount e.fn.name == 0 || fcloseOffsetsOK e) = true := by
  decide +kernel

local macro "check_fclose_sym" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact blocksOfChecked (count := fcloseCount)
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place)
    (by decide +kernel))

private theorem fcloseBlocks_closed :
    ∀ {f e}, 0 < fcloseCount f → image.entry f = some e →
      ∀ b body, e.func.blocks b = some body →
        ClosureCertificate.targets fcloseCount f body = true := by
  intro f e hpos
  have hmem : f ∈ fcloseClosureNames := (fcloseCount_pos_iff f).mp hpos
  simp only [fcloseClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · check_fclose_sym "__aio_close" Fn.__aio_close.fn place___aio_close Fn.__aio_close.blocks_past
  · check_fclose_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · check_fclose_sym "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.blocks_past
  · check_fclose_sym "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past
  · check_fclose_sym "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past
  · check_fclose_sym "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past
  · check_fclose_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past
  · check_fclose_sym "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past
  · check_fclose_sym "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past
  · check_fclose_sym "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.blocks_past
  · check_fclose_sym "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past
  · check_fclose_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past
  · check_fclose_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past
  · check_fclose_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
  · check_fclose_sym "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file Fn.__unlist_locked_file.blocks_past
  · check_fclose_sym "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past
  · check_fclose_sym "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past
  · check_fclose_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past
  · check_fclose_sym "fclose" Fn.fclose.fn place_fclose Fn.fclose.blocks_past
  · check_fclose_sym "fflush" Fn.fflush.fn place_fflush Fn.fflush.blocks_past
  · check_fclose_sym "free" Fn.free.fn place_free Fn.free.blocks_past
  · check_fclose_sym "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.blocks_past
  · check_fclose_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
  · check_fclose_sym "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.blocks_past
  · check_fclose_sym "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past

def fcloseCertificate : ClosureCertificate where
  count := fcloseCount
  userPC := fcloseUserPC
  blocks := fcloseBlocks_closed
  addresses := by
    intro f e member found i
    obtain ⟨registered, name⟩ := Image.ofList_entry_eq_some found
    have ok := List.all_eq_true.mp fcloseOffsetsChecked _ registered
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with zero | yes
    · exfalso; rw [name] at zero; omega
    · have hok := List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))
      rw [name] at hok
      exact fcloseUserPC_of_ok hok

noncomputable def fcloseClosure : Interior.Closure where
  names :=
    { names := fcloseClosureNames
      member := fcloseMember
      names_mem := fun _ => Iff.rfl
      depthAt := fileDepth
      maxDepth := fileMaxDepth
      maxDepthImage := fileMaxDepth_image
      registered := fcloseRegistered }
  certificate := fcloseCertificate
  certificateMember := fun f hf => (fcloseCount_pos_iff f).mpr hf

theorem fclose_mem_fcloseClosure : "fclose" ∈ fcloseClosure.names.names := by decide +kernel

theorem fcloseClosure_noEp :
    ∀ f b fpOff fpDelta, ¬ fcloseClosure.names.isEpilogue f b fpOff fpDelta :=
  fun _ _ _ _ h => h

/-! ## 3. PC exclusion lemmas for `fopenClosure` and `fcloseClosure` -/

/-- Every interior state of a `ScratchDepth.Interior.Walked fcloseClosure` invocation satisfies
    `SiteFacts l now` and cannot lie at `Cut.weights`. -/
theorem fclose_siteFacts_and_notStop {l entry start stack now x}
    (w : Walked fcloseClosure l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    SiteFacts l now ∧ ¬ Here Concrete.carry l .weights x.machine := by
  have hpc : (atPrefix l now).RIP ≠ 0x40639d ∧ (atPrefix l now).RIP ≠ 0x406040 ∧
      (atPrefix l now).RIP ≠ 0x401040 ∧ x.machine.RIP ≠ Cut.weights.pc := by
    have atEq := inside.physical.2
    cases loc : w.location inside with
    | user run _ =>
      have h := (w.interiorPC inside).2 run
      refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      rw [← atEq]; exact h.2.2.2.1
    | pending _ _ _ kpc =>
      have hk : (atPrefix l now).RIP = Machine.syscallEntry :=
        (congrArg (fun s : KernelState => s.RIP) atEq).trans kpc
      rw [hk, kpc]
      exact ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨Llama2c.Main.BuildTokenizerSampler.siteFactsOfOrdinary (fun p hp => ?_), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hpc.1
    · exact hpc.2.1
    · exact hpc.2.2.1
  · intro atW
    exact hpc.2.2.2 atW.1.1.rip

/-- Every interior state of a `ScratchDepth.Interior.Walked fopenClosure` invocation avoids `calloc`,
    `free`, `exit`, and `Cut.weights.pc`. -/
theorem fopen_pcBounds {l entry start stack now x}
    (w : Walked fopenClosure l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    (atPrefix l now).RIP ≠ 0x406040 ∧ (atPrefix l now).RIP ≠ 0x406127 ∧
      (atPrefix l now).RIP ≠ 0x401040 ∧ ¬ Here Concrete.carry l .weights x.machine := by
  have hpc : (atPrefix l now).RIP ≠ 0x406040 ∧ (atPrefix l now).RIP ≠ 0x406127 ∧
      (atPrefix l now).RIP ≠ 0x401040 ∧ x.machine.RIP ≠ Cut.weights.pc := by
    have atEq := inside.physical.2
    cases loc : w.location inside with
    | user run _ =>
      have h := (w.interiorPC inside).2 run
      refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      rw [← atEq]; exact h.2.2.2.1
    | pending _ _ _ kpc =>
      have hk : (atPrefix l now).RIP = Machine.syscallEntry :=
        (congrArg (fun s : KernelState => s.RIP) atEq).trans kpc
      rw [hk, kpc]
      exact ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨hpc.1, hpc.2.1, hpc.2.2.1, fun atW => hpc.2.2.2 atW.1.1.rip⟩

/-! ## 4. Syscall-reply `CallFacts` preservation and `fcloseTraceSpec` -/

private theorem completedSyscall_extract {tid f site cont stack regs answers call task e}
    {x : State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hcomp : Ladder.completedSyscall Spec.P x.machine answers = some call) :
    call.number = (e.context.get .rax &&& 0xffffffff).toNat ∧
      call.arguments = Engine.syscallArguments e.context := by
  have hfilt := (quiet.task pend.current found).filters
  unfold Ladder.completedSyscall at hcomp
  rw [pend.current] at hcomp
  simp only [Bind.bind, Option.bind, found, phase, hfilt, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
  cases hexec : Syscalls.execute x.machine.external
      (BitVec.ofNat 64 (e.context.get .rax &&& 0xffffffff).toNat)
      (Engine.syscallArguments e.context) answers with
  | error _ => rw [hexec] at hcomp; dsimp only at hcomp; cases hcomp
  | ok eff =>
    rw [hexec] at hcomp; dsimp only at hcomp
    cases hcs : Engine.completeSyscall Spec.P x.machine tid eff with
    | reject | gap _ | brokenInvariant _ => rw [hcs] at hcomp; dsimp only at hcomp; cases hcomp
    | next _ _ =>
      rw [hcs] at hcomp; dsimp only at hcomp
      cases hout : eff.outcome <;>
        simp only [hout, Option.pure_def, Option.some.injEq, reduceCtorEq] at hcomp
      all_goals (subst hcomp; exact ⟨rfl, rfl⟩)

private theorem openReady_changeMode {k : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (h2 : a.arg2 = Spec.Llama2c.openFlagsRO)
    (h2' : a'.arg2 = Spec.Llama2c.openFlagsRO)
    (ready : OpenLookup.Ready k a) : OpenLookup.Ready k a' := by
  obtain ⟨task, proc, lim, sp, tbl, ctx, h1_, h2_, h3_, h4_, h5_, h6_, acc, gap⟩ := ready
  have qEq : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h2, OpenLookup.readOnlyRequest]
  have qEq' : (Open.Arguments.decode a').toRequest = OpenLookup.readOnlyRequest a.arg1 a'.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h1, h2', OpenLookup.readOnlyRequest]
  rw [qEq] at acc gap
  refine ⟨task, proc, lim, sp, tbl, ctx, h1_, h2_, h3_, h4_, h5_, h6_, ?_⟩
  change Musl.OpenPathAccess k sp _ ∧ Musl.OpenNoGap k _ _
  rw [qEq']
  exact ⟨acc, gap⟩

private theorem openRelease_changeMode {k : KernelData} {a a' : RawArguments} {file : FileId}
    (h1 : a'.arg1 = a.arg1) (h2 : a.arg2 = Spec.Llama2c.openFlagsRO)
    (h2' : a'.arg2 = Spec.Llama2c.openFlagsRO)
    (rel : OpenLookup.Release k a file) : OpenLookup.Release k a' file := by
  intro task proc lim sp tbl ctx h1_ h2_ h3_ h4_ h5_ h6_
  obtain ⟨f⟩ := rel task proc lim sp tbl ctx h1_ h2_ h3_ h4_ h5_ h6_
  have qEq : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h2, OpenLookup.readOnlyRequest]
  have qEq' : (Open.Arguments.decode a').toRequest = OpenLookup.readOnlyRequest a.arg1 a'.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h1, h2', OpenLookup.readOnlyRequest]
  rw [qEq] at f
  rw [qEq']
  exact ⟨⟨f.path, f.inode, f.prepared, f.lookup, f.opened, f.ordinary, f.noTruncate⟩⟩

private theorem expiredKernelRoom {a b : KernelData} {ptr : BitVec 64} {token : Bool}
    (h : TimersExpired a b) (room : OpenEntry.KernelRoom a ptr token) :
    Nonempty (OpenEntry.KernelRoom b ptr token) := by
  induction h with
  | refl => exact ⟨room⟩
  | expire tm found target armed rest ih =>
    exact ih { room with noKvm := noKvm_expiredKernel room.noKvm _ _ _ _ }

theorem openReply_preserves {a : Fopen.Context} {tid f site cont stack regs answers raw m}
    {x z : State image}
    (readyA : Fopen.TimerReady a)
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (reply : Fopen.TimerReply a tid (x.machine, .reply answers) raw m) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, hok, hnum2, harg1, _⟩ := reply.completed
  cases heqAns
  obtain ⟨_, _, vReq, _, _, _, reqV⟩ := OpenEntry.request readyA.layout []
  obtain ⟨start, expired, phBefore⟩ := reply.before
  obtain ⟨env⟩ := readyA.resources
  obtain ⟨rmExp⟩ := expiredKernelRoom expired env
  obtain ⟨rmX⟩ := Fopen.kernelPhase rmExp phBefore (phBefore.current.symm.trans reply.current)
  have fsX : x.machine.external.fileSystem = a.caller.mem.fileSystem := by
    obtain ⟨_, eqIn⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
    have pfs : x.machine.external.fileSystem = start.fileSystem := by
      simpa using congrArg KernelData.fileSystem phBefore.eq_tasks
    rw [pfs, (expiredFileFrame expired).1]
    change (StackWords.save _ _ _).fileSystem = _
    rw [eqIn]
  obtain ⟨rV, relV⟩ := readyA.lookup x.machine.external vReq fsX reqV rmX
  have hflags : call.arguments.arg2 = Spec.Llama2c.openFlagsRO := by
    have ha := hok.2.1
    rw [hnum2] at ha
    simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write,
      Spec.Llama2c.SYS_open] using ha
  have h1Eq : call.arguments.arg1 = (callArguments vReq).arg1 := harg1.trans reqV.path.symm
  have readyCall := openReady_changeMode h1Eq reqV.flags hflags rV
  have relCall := openRelease_changeMode h1Eq reqV.flags hflags relV
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend facts.quiet found phase hcomp
  have hOpenNum : (e.context.get .rax &&& 0xffffffff) = Open.number := by
    apply BitVec.eq_of_toNat_eq
    simpa [Open.number] using hnum.symm.trans hnum2
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain rfl := Option.some.inj (found.symm.trans found0)
  cases phase.symm.trans phase0
  rcases OpenLookup.every readyCall relCall facts.kvm answers profileCpu with
    ⟨err, bad⟩ | ⟨val', dst', rep, ran'⟩
  · have hrej := pend.reply_input (K := instrs.knows) facts.quiet
      (by rw [← hnum0, hOpenNum, ← hargs0, ← hargs]; exact bad)
    rw [go] at hrej; contradiction
  · obtain ⟨_, _, _, _, _, hres⟩ := rep
    have hfields : dst'.current = x.machine.external.current ∧
        dst'.tasks = x.machine.external.tasks ∧ dst'.processes = x.machine.external.processes ∧
        NoKvm dst' ∧ ∀ id, dst'.socket? id = none := by
      rcases hres with ⟨_, _, rfl⟩ | ⟨fd', hlow, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, facts.kvm, facts.socketAbsent⟩
      · exact ⟨rfl, rfl, rfl, OpenLookup.Result.noKvm (.inr ⟨fd', hlow, rfl, rfl⟩) facts.kvm,
          fun id => facts.socketAbsent id⟩
    exact ⟨val', dst', by rw [hOpenNum, ← hargs]; exact ran', hfields.1, hfields.2.1,
      hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2⟩

private theorem closeKernel_sockets {k : KernelData} (nk : NoKvm k) (task : Task)
    (fd : Nat) (id : OpenFileId) :
    (closeKernel k task fd id).sockets = k.sockets := by
  unfold closeKernel
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have hk : NoKvm closed := ⟨nk.files, nk.vms⟩
  change (if closed.openFileHeld id then closed else releasedFileResources closed id).sockets = k.sockets
  split
  · rfl
  · simp only [releasedFileResources, releaseDriver_noKvm hk id]
    have hdrop : ∀ s : KernelData, s.dropUnopenedPipes.sockets = s.sockets := fun _ => rfl
    rw [hdrop]
    repeat' split
    all_goals rfl

private theorem closeOutcome_changeArgs {k dst : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (eff : CloseOutcome k a 0 dst) :
    CloseOutcome k a' 0 dst := by
  generalize hval : (0 : BitVec 64) = val at eff
  cases eff with
  | badf => contradiction
  | @closed task table entry htask htable hslot hfile hgap =>
    rw [← h1] at hslot hgap ⊢
    exact .closed htask htable hslot hfile hgap

theorem closeReply_preserves {tid f site cont stack regs answers arg0 k0}
    {x z : State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (comp : CallRecord.Completed tid 3 arg0.arg1 0 (x.machine, .reply answers))
    (eff0 : CloseOutcome x.machine.external arg0 0 k0) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, _, hnum3, harg1, _⟩ := comp
  cases heqAns
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend facts.quiet found phase hcomp
  have hCloseNum : (e.context.get .rax &&& 0xffffffff) = Close.number := by
    apply BitVec.eq_of_toNat_eq
    simpa [Close.number] using hnum.symm.trans hnum3
  have effCall : CloseOutcome x.machine.external (Engine.syscallArguments e.context) 0 k0 :=
    closeOutcome_changeArgs ((congrArg RawArguments.arg1 hargs).symm.trans harg1) eff0
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain rfl := Option.some.inj (found.symm.trans found0)
  cases phase.symm.trans phase0
  have hpkt := Close.packet effCall facts.kvm answers profileCpu
  have hrun : Syscalls.execute x.machine.external Close.number (Engine.syscallArguments e.context)
      answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    cases answers with
    | nil =>
      have hrej := pend.reply_input (K := instrs.knows) facts.quiet
        (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
      rw [go] at hrej; contradiction
    | cons item rest =>
      cases item with
      | value n =>
        cases n with
        | zero =>
          cases rest with
          | nil => simpa only [↓reduceIte] using hpkt
          | cons _ _ =>
            have hrej := pend.reply_input (K := instrs.knows) facts.quiet
              (by rw [← hnum0, hCloseNum, ← hargs0]; simpa only [List.cons_ne_nil, ↓reduceIte] using hpkt)
            rw [go] at hrej; contradiction
        | succ _ =>
          have hrej := pend.reply_input (K := instrs.knows) facts.quiet
            (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
          rw [go] at hrej; contradiction
      | _ =>
        have hrej := pend.reply_input (K := instrs.knows) facts.quiet
          (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
        rw [go] at hrej; contradiction
  generalize hv : (0 : BitVec 64) = val at effCall
  cases effCall with
  | badf => contradiction
  | @closed t_ tbl_ ent_ _ _ _ _ _ =>
    have rk := closeKernel_releaseKept facts.kvm t_
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ent_.openFileId
    have hsocks := closeKernel_sockets facts.kvm t_
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ent_.openFileId
    exact ⟨0, _, by rw [hCloseNum]; exact hrun, rk.current, rk.tasks, rk.processes, rk.noKvm,
      fun id => by simpa only [KernelData.socket?, hsocks] using facts.socketAbsent id⟩

theorem fopenPost_expiryKeeps (tid : Tid) (a : Fopen.Context)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => (Fopen.timerSpec tid).post a { o with store := k } rs) := by
  intro k file opened st dl tm found target armed ⟨hret, hdf, hres⟩
  refine ⟨hret, hdf, ?_⟩
  cases hres with
  | denied rep err ax sav zero frame errno exp =>
    exact .denied rep err ax sav zero frame errno (exp.appendExpiry tm found target armed)
  | opened rep sav child fdPost nz eqAx exp =>
    exact .opened rep sav child fdPost nz eqAx (exp.appendExpiry tm found target armed)
  | failed rep sav child fdPost z closed zero exp =>
    exact .failed rep sav child fdPost z closed zero (exp.appendExpiry tm found target armed)

theorem fclosePost_expiryKeeps (tid : Tid) (a : Fclose.Context)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => (Fclose.Timer.spec tid).post a { o with store := k } rs) := by
  intro k file opened st dl tm found target armed ⟨hret, hax, hrest, mid, recs, hc, w, inner, res, H',
    hrs, hcl, hhook, hpost, hexp, hrep, hkept, howns, hrule⟩
  have h1 : TimersExpired k (expiredKernel k file st dl tm) :=
    TimersExpired.expire tm found target armed (.refl _)
  have hmem := h1.memory
  have hload := Musl.memLoad_of_memory hmem.1 hmem.2.1
  refine ⟨hret, hax, hrest, mid, recs, hc, w, inner, res, H', hrs, hcl, hhook, hpost,
    hexp.appendExpiry tm found target armed, ?_, ?_, ?_, hrule⟩
  · exact ⟨(hload _ _).trans hrep.head, fun hp => (hload _ _).trans (hrep.previous hp),
      fun hn => (hload _ _).trans (hrep.next hn)⟩
  · intro range hmemR i hi
    rw [← hkept range hmemR i hi]
    unfold memByte
    simp only [PhysicalMemory.read, Machine.Platform.readByte, hmem.1, hmem.2.1]
  · exact howns

/-- Trace-retaining `fclose` spec: identical `pre` to `Fclose.Timer.spec tid`,
    while retaining `HeapTrace`, `HeapPost`, and address-space equalities so
    every heap reply directly carries `HeapReply` and preserves page `0x400`. -/
def fcloseTraceSpec (tid : Tid) : CallsSpec where
  Ctx := Fclose.Context
  pre := (Fclose.Timer.spec tid).pre
  post a o rs :=
    ∃ mid records heapCalls sel inner out2 H', rs = records ++ heapCalls ∧
      Fclose.Timer.Closed a tid mid records ∧ HeapTrace sel (FileHeap.rule tid) heapCalls ∧
      Mallocng.HeapPost (a.heap inner) out2 H' Mallocng.freeScratch none ∧
      Memory.space inner.mem = Memory.space a.caller.mem ∧
      Memory.space o.store = Memory.space out2.store

private theorem fcloseTraceCallback {a o rs tid} (h : Close.TimerReady a)
    (post : Close.timerSpec.post a o rs) (t : CallsTaskEntry a.caller.mem tid) :
    a.caller.Returns o ∧ word o.values 0 = 0 ∧ o.values[22] = a.caller.args[22] ∧
    CallsTaskEntry o.store tid ∧ Memory.space o.store = Memory.space a.caller.mem ∧
    ∃ e, rs = [e] ∧ CallRecord.Completed tid 3 (a.fd.signExtend 64) 0 e := by
  obtain ⟨start, nominal, before, nominalPost, after_, eq⟩ := post
  obtain ⟨abi, zero, site, ans, id, args, k, m, log, cur, phase, _, _, _, result, back, _, _, _, spM, _, store, record, df⟩ := nominalPost
  have initial := Fclose.taskStore t (Close.spillFrame a.caller)
  have startTask := initial.of_tasks before.memory.2.2.1 before.memory.2.2.2
  have same := Option.some.inj (cur.symm.trans (phase.current.trans startTask.current)); subst id
  obtain ⟨_, saved⟩ := (Close.spillFrame a.caller).eq
  have nk := phase.noKvm (expiredNoKvm before (by rw [saved]; exact ⟨h.kvm.files, h.kvm.vms⟩))
  obtain ⟨current, tasks, _, _⟩ := result.kept nk
  have dst : CallsTaskEntry m tid := ⟨back.current.trans (current.trans cur),
    ((startTask.alone.phaseChanged phase).of_tasks tasks).phaseChanged back⟩
  have nominalTask : CallsTaskEntry nominal.store tid := by
    rw [store]; exact Fclose.taskStore dst (KeptBytes.store _ _ _)
  have hsp : Memory.space o.store = Memory.space a.caller.mem := by
    have s1 : Memory.space o.store = Memory.space nominal.store := congrArg (·.getD {}) after_.memory.1
    have s2 : Memory.space nominal.store = Memory.space m := by
      rw [store]; exact (KeptBytes.store m (a.caller.rsp - 16) (0x40ef27 : Ptr)).space
    have s3 : Memory.space m = Memory.space site.external := congrArg (·.getD {}) spM
    have s4 : Memory.space site.external = Memory.space start :=
      congrArg (·.getD {}) (phase.memory startTask.current).1
    have s5 : Memory.space start = Memory.space (Close.saved a.caller) := congrArg (·.getD {}) before.memory.1
    have s6 : Memory.space (Close.saved a.caller) = Memory.space a.caller.mem := (Close.spillFrame a.caller).space
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  refine ⟨?_, ?_, ?_, nominalTask.of_tasks after_.memory.2.2.1 after_.memory.2.2.2, hsp, _, log, record⟩
  all_goals rw [eq]; assumption

theorem fcloseTraceContract (tid : Tid) :
    SatisfiesCalls image "fclose" (fcloseTraceSpec tid) := by
  obtain ⟨cost, free⟩ := Mallocng.public_free_satisfies (FileHeap.rule tid) 0
  intro _
  refine ⟨cost + 135, fun a v m _ pre s => ?_⟩
  obtain ⟨⟨rfl, rfl⟩, current, h⟩ := pre
  obtain ⟨t, f, cb, u, ent, enter, path, flush, close, bp, dfCb⟩ := Fclose.startDF h.start s
  have ready := h.close f cb flush close
  have activation : Close.timerSpec.pre (a.cb cb) cb.args cb.mem := ⟨⟨rfl, rfl⟩, ready⟩
  obtain ⟨g, callee, run⟩ := Close.timerBudget 0 (a.cb cb) cb.args cb.mem (Nat.le_refl _) activation
    (Fclose.frame 3 Fclose.closePC :: s)
  have same := Option.some.inj (enter.symm.trans callee); subst g
  refine ⟨t, ent, ?_⟩
  intro K L id cur alone α obs base
  have eq := Option.some.inj (cur.symm.trans current); subst id
  have tasks := Fclose.startTask (show CallsTaskEntry a.caller.mem tid from ⟨cur, alone⟩) flush close
  have tail_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
      (29 + (cost + 65)) base u := by
    apply (run K L tid tasks.current tasks.alone α obs base).thenNext (b := cost + 65)
    intro events state end_
    rcases end_ with ((⟨F, mid, rs, hf, last, stack, out_, post, rfl⟩ | ⟨_, _, stop, _⟩) | ⟨_, _, fault, _⟩)
    · have returned : ReturnThread image (Fclose.frame 3 Fclose.closePC :: s) mid state := ⟨F, hf, last, stack, out_⟩
      have wr := (h.start.callback f flush).2.2
      obtain ⟨ret, zero, df, tasksAfter, spMid, record⟩ := fcloseTraceCallback ready post tasks
      have res := close.closeResume wr ret s
      have reg := close.live ret
      have status := ret.2.2.2.1.trans bp
      have closed : Fclose.Timer.Closed a tid mid rs := ⟨⟨f, cb, flush, close, bp, post⟩, record⟩
      obtain ⟨rep, room⟩ := h.release tid mid rs closed
      obtain ⟨inner, w, t2, enter2, path2, args, r, bp2, flag⟩ :=
        Fclose.releasePathDF reg rep h.regular zero room s
      rw [status] at bp2
      obtain ⟨preFree, footer, keep⟩ := h.heap tid mid rs closed inner w args r bp2 (flag.trans (df.trans dfCb))
      have arg : word inner.args 7 = Fclose.fp a.caller := args.arg _ rfl
      have owned : FileHeap.owns a.H inner.mem (word inner.args 7) allocationBytes := by rw [arg]; exact h.owned
      have task2 := Fclose.freeTask tasksAfter args
      have spInner : Memory.space inner.mem = Memory.space a.caller.mem := by
        obtain ⟨_, frRel⟩ := Fclose.releaseFrame args
        have spCb : Memory.space cb.mem = Memory.space a.caller.mem := by
          rw [close.mem]
          apply (KeptBytes.store _ _ _).space.trans
          apply ((Fflush.pushFrame f).trans (Fflush.clearFrame _ _)).space.trans
          rw [flush.mem]
          exact ((Fflush.pushFrame a.caller).trans (KeptBytes.store _ _ _)).space
        exact frRel.space.trans (spMid.trans spCb)
      obtain ⟨g2, ent2, run2⟩ := free (a.heap inner) inner.args inner.mem (Nat.le_refl _)
        (FileHeap.free_pre preFree task2.current (.inr owned))
        (Fclose.frame 22 Fclose.Hook.file.pc :: s)
      have same2 := Option.some.inj (enter2.symm.trans ent2); subst g2
      have tail2 : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
          (cost + 7) (base ++ callsObserved obs rs) t2 := by
        apply (run2 K L tid task2.current task2.alone α obs (base ++ callsObserved obs rs)).thenNext (b := 7)
        intro events2 state2 boundary
        rcases boundary.returnOrStop with ⟨out2, heapEvents, returned2, postFree, rfl⟩ | ⟨_, _, stop2, _⟩
        · obtain ⟨o, H', finish_, _, _, storeEq, _, heap, _, _, _⟩ :=
            Fclose.afterFree footer preFree.inv args r postFree
          have pc := args.guard room.free
          have resume2 : Thread.ret image (Fclose.frame 22 Fclose.Hook.file.pc :: s) out2 =
              .next (Fclose.block 22 Fn.fclose.b22 out2.values out2.store s) := by
            have tag : out2.tag = some ⟨64, Fclose.Hook.file.pc⟩ :=
              heap.returns.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) pc)
            rw [Thread.ret_call_of_accepts (guard := some ⟨64, Fclose.Hook.file.pc⟩)
              (by rw [tag]; decide), Thread.enter_of_func Fclose.lookup]; rfl
          apply CallsStep.step (returned2.step.trans resume2)
          apply CallReturn.segmentReturning finish_ rfl s (fun loc => loc "fclose" _ 22 _ Fclose.lookup rfl)
          intro z actual elapsed ending
          apply CallsEnd.of_returnThread (rs := rs ++ heapEvents) ending
          · have spActual : Memory.space actual = Memory.space out2.store :=
              (congrArg (·.getD {}) elapsed.memory.1).trans (by rw [storeEq]; rfl)
            exact ⟨mid, rs, heapEvents, _, inner, out2, H', rfl, closed, postFree.1, heap, spInner, spActual⟩
          · simp [callsObserved, List.flatMap_append, List.append_assoc]
        · exact False.elim stop2
      obtain ⟨j2, cap2, steps2⟩ := path2
      have after_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
          (cost + 64) (base ++ callsObserved obs rs)
          (Fclose.block 3 Fn.fclose.b3 mid.values mid.store s) :=
        (CallsInvariant.steps (fun loc => loc "fclose" _ 3 _ Fclose.lookup rfl) steps2 tail2).mono (by omega)
      exact CallsStep.step (returned.step.trans res) after_
    · exact False.elim stop
    · exact False.elim fault
  obtain ⟨j, cap, steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by omega)

/-! ## 5. Unconditional `ScratchDepth.Interior.Walked` and `GenericRankedReturnLogged` on the sub-closures -/

theorem fopenWalked_sub
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {a : Fopen.Context}
    {args : Values Value Reg.count} {t : Thread KernelData}
    (pre : (Fopen.timerSpec l.tid).pre a args start.machine.external)
    (enter : Thread.enterFn image "fopen" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + fopenClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked fopenClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    (∃ raw m, Fopen.TimerReply a l.tid r raw m) ∨
    (∃ selected, HeapReply selected r) ∨
    (∃ m final_, Fopen.TimerClosed l.tid a.token r m final_)
  refine stdio_admitted_walk_of_trace fopenClosure fopenClosure_noEp (R := R)
    fopen_mem_fopenClosure (fopenTimerContract l.tid)
    (fun _ _ _ hpre => ⟨hpre.1.2 ▸ hpre.2.2.quiet.quiet, hpre.1.2 ▸ hpre.2.2.quiet.kvm⟩)
    (fun o rs hpost r hr => by
      cases hpost.2.2 with
      | denied rep _ _ _ _ _ _ _ =>
        obtain rfl := List.mem_singleton.mp hr
        exact .inl ⟨_, _, rep⟩
      | opened rep _ _ fdPost _ _ _ =>
        rcases List.mem_cons.mp hr with rfl | hfd
        · exact .inl ⟨_, _, rep⟩
        · obtain ⟨_, actual, _, _⟩ := fdPost
          exact .inr (.inl ⟨_, actual.2.1.replies r hfd⟩)
      | failed rep _ _ fdPost _ closed _ _ =>
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact .inl ⟨_, _, rep⟩
        · rcases List.mem_append.mp hrest with hfd | hcl
          · obtain ⟨_, actual, _, _⟩ := fdPost
            exact .inr (.inl ⟨_, actual.2.1.replies r hfd⟩)
          · obtain rfl := List.mem_singleton.mp hcl
            exact .inr (.inr ⟨_, _, closed⟩))
    (fun agX pend factsX go runZ hr => by
      rcases hr with ⟨raw, m, rep⟩ | ⟨sel, hrep⟩ | ⟨m, fin_, closed⟩
      · exact openReply_preserves pre.2.2 pend factsX go rep
      · exact (acceptedHeap agX pend go runZ factsX hrep).2
      · obtain ⟨arg0, k0, harg0, heff0, _⟩ := closed.effect
        exact closeReply_preserves pend factsX go (harg0.symm ▸ closed.completed) heff0)
    pre (fun _ _ _ h => h.elim) enter ag run only floor sockets zombies

theorem fcloseWalked_sub
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {a : Fclose.Context}
    {args : Values Value Reg.count} {t : Thread KernelData}
    (pre : (Fclose.Timer.spec l.tid).pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fclose" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + fcloseClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked fcloseClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    (∃ arg0 k0, CallRecord.Completed l.tid 3 arg0.arg1 0 r ∧ CloseOutcome r.1.external arg0 0 k0) ∨
    (∃ sel, HeapReply sel r)
  refine stdio_admitted_walk_mayFault fcloseClosure fclose_mem_fcloseClosure
    (fcloseTraceContract l.tid) pre quiet kvm (fun _ _ h => h.elim) (fun h => by cases h)
    (fun _ _ _ _ => EpilogueFpAt.vacuous fcloseClosure_noEp)
    (replyOk_of_trace (S := fcloseTraceSpec l.tid) (c := a) (R := R)
      (fun o rs hpost r hr => by
        obtain ⟨mid, records, heapCalls, sel, _, _, _, rfl, closed, htrace, _, _, _⟩ := hpost
        rcases List.mem_append.mp hr with hrec | hheap
        · obtain ⟨e0, rfl, hcomp⟩ := closed.record
          obtain rfl := List.mem_singleton.mp hrec
          obtain ⟨_, cb, _, _, _, hclosePost⟩ := closed.calls
          obtain ⟨_, _, _, hnom, _, _⟩ := hclosePost
          obtain ⟨_, _, _, _, _, arg0, k0, _, logEq, _, _, _, hargEq, _, heff0, _, _, _, _, _, _, _, _, _⟩ := hnom
          cases logEq
          exact .inl ⟨arg0, k0, hargEq.symm ▸ hcomp, heff0⟩
        · exact .inr ⟨sel, htrace.replies r hheap⟩)
      (fun _ _ h => False.elim h) (fun h => by cases h)
      (fun agX pend factsX go runZ hr => by
        rcases hr with ⟨arg0, k0, hcomp, heff0⟩ | ⟨sel, hrep⟩
        · exact closeReply_preserves pend factsX go hcomp heff0
        · exact (acceptedHeap agX pend go runZ factsX hrep).2))
    enter ag run only floor sockets zombies

/-- `GenericRankedReturnLogged` for `fcloseTraceSpec`, giving `ScopedRank` with
    `HeapTrace` at every interior state of `fclose`. -/
theorem fcloseTraceRankedReturn_sub
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {a : Fclose.Context}
    {args : Values Value Reg.count} {t : Thread KernelData}
    (pre : (Fclose.Timer.spec l.tid).pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fclose" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + fcloseClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericRankedReturnLogged l entry start stack (fcloseTraceSpec l.tid) a :=
  (fcloseWalked_sub pre quiet kvm enter ag run only floor sockets zombies).rankedReturnLogged
    (fcloseTraceContract l.tid) pre enter run only (fun _ _ h => h.elim)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => h)

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
