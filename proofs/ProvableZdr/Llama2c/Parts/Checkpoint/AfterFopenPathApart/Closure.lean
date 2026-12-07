import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart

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
open ProvableZdr.Llama2c.Certificates.FileReader.Closure

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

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

/-- All direct and enumerated indirect targets of the linked fopen family. -/
def fopenCertificate : ClosureCertificate where
  count := fopenCount
  userPC := fun _ _ => True
  blocks := fopenBlocks_closed
  addresses := fun _ _ _ => trivial

theorem fopenLocal {root t s} (atCursor : ThreadAt instrs root t s)
    (member : fopenCertificate.Member t.fn) : ExpiryLocal code t.cursor.body := by
  apply cursor_local_for (layout := layout fileInteriorClosure) atCursor
  have h := (fopenCount_pos_iff _).mp member
  exact (by decide +kernel : fopenClosureNames ⊆ fileClosureNames) h

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart
