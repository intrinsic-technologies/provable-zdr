import ProvableZdr.Llama2c.Img.Frames0
import ProvableZdr.Llama2c.Img.Frames1

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86Proofs.VM ProvableZdr.Llama2c.Img

/-- The union of the direct-call closures of malloc, calloc and free in the
    fixed image. Every successful call and tail edge must prove membership. -/
def allocatorNames : List Sym := [
  "__errno_location",
  "__libc_free",
  "__libc_malloc_impl",
  "__lock",
  "__malloc_alloc_meta",
  "__malloc_allzerop",
  "__mmap",
  "__mprotect",
  "__munmap",
  "__syscall_ret",
  "__unlock",
  "__vm_wait",
  "alloc_slot",
  "calloc",
  "free",
  "get_meta",
  "malloc",
  "memcpy",
  "memset",
  "nontrivial_free"]

/-- Candidate depths at block entry come from the linked frame tables.
    The instruction and terminal proofs verify them at each reachable edge. -/
noncomputable def allocatorDepth (fn : Sym) (b : Nat) : Nat :=
  let frame := match fn with
    | "__errno_location" => Fn.__errno_location.blockFrame b
    | "__libc_free" => Fn.__libc_free.blockFrame b
    | "__libc_malloc_impl" => Fn.__libc_malloc_impl.blockFrame b
    | "__lock" => Fn.__lock.blockFrame b
    | "__malloc_alloc_meta" => Fn.__malloc_alloc_meta.blockFrame b
    | "__malloc_allzerop" => Fn.__malloc_allzerop.blockFrame b
    | "__mmap" => Fn.__mmap.blockFrame b
    | "__mprotect" => Fn.__mprotect.blockFrame b
    | "__munmap" => Fn.__munmap.blockFrame b
    | "__syscall_ret" => Fn.__syscall_ret.blockFrame b
    | "__unlock" => Fn.__unlock.blockFrame b
    | "__vm_wait" => Fn.__vm_wait.blockFrame b
    | "alloc_slot" => Fn.alloc_slot.blockFrame b
    | "calloc" => Fn.calloc.blockFrame b
    | "free" => Fn.free.blockFrame b
    | "get_meta" => Fn.get_meta.blockFrame b
    | "malloc" => Fn.malloc.blockFrame b
    | "memcpy" => Fn.memcpy.blockFrame b
    | "memset" => Fn.memset.blockFrame b
    | "nontrivial_free" => Fn.nontrivial_free.blockFrame b
    | _ => none
  (frame.map BlockFrame.depth).getD 0

end ProvableZdr.Mallocng.ScratchDepth.Interior
