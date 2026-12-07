import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Symbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.LockOperands
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeLibcFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeGetMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeNontrivialFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeUnlock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeErrnoLocation
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMunmap
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeVmWait
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeSyscallRet
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeLock

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86Proofs.VM ProvableZdr.Llama2c.Img
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

theorem symbolFree : Symbol "free" := by
  check_symbol "free" Fn.free.fn place_free Fn.free.instrs_from0 Fn.free.blocks_past Fn.free.instrs_b0
    1 decodeFree, (quickBlocks (n := 1) (blocks := Fn.free.instrs_from0)
      (first := Fn.free.instrs_b0 place_free) (by decide +kernel))

private theorem libcFreeBlocks (b : Nat) (inside : b < 39) :
    GuardedBlock (List.getD Fn.__libc_free.instrs_from0 b (Fn.__libc_free.instrs_b0 place___libc_free)) := by
  have checked : ∀ j : Fin 39, (([20] : List Nat).contains j.val || quick (List.getD Fn.__libc_free.instrs_from0 j.val (Fn.__libc_free.instrs_b0 place___libc_free))) = true := by decide +kernel
  by_cases h20 : b = 20
  · subst b; exact libcFree20
  apply quick_sound
  have row := checked ⟨b,inside⟩
  simpa [List.contains_cons,h20] using row

theorem symbolLibcFree : Symbol "__libc_free" := by
  check_symbol "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.instrs_from0 Fn.__libc_free.blocks_past Fn.__libc_free.instrs_b0
    39 decodeLibcFree, libcFreeBlocks

theorem symbolGetMeta : Symbol "get_meta" := by
  check_symbol "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.instrs_from0 Fn.get_meta.blocks_past Fn.get_meta.instrs_b0
    28 decodeGetMeta, (quickBlocks (n := 28) (blocks := Fn.get_meta.instrs_from0)
      (first := Fn.get_meta.instrs_b0 place_get_meta) (by decide +kernel))

private theorem nontrivialFreeBlocks (b : Nat) (inside : b < 68) :
    GuardedBlock (List.getD Fn.nontrivial_free.instrs_from0 b (Fn.nontrivial_free.instrs_b0 place_nontrivial_free)) := by
  have checked : ∀ j : Fin 68, (([12,57] : List Nat).contains j.val || quick (List.getD Fn.nontrivial_free.instrs_from0 j.val (Fn.nontrivial_free.instrs_b0 place_nontrivial_free))) = true := by decide +kernel
  by_cases h12 : b = 12
  · subst b; exact nontrivialFree12
  by_cases h57 : b = 57
  · subst b; exact nontrivialFree57
  apply quick_sound
  have row := checked ⟨b,inside⟩
  simpa [List.contains_cons,h12,h57] using row

theorem symbolNontrivialFree : Symbol "nontrivial_free" := by
  check_symbol "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.instrs_from0 Fn.nontrivial_free.blocks_past Fn.nontrivial_free.instrs_b0
    68 decodeNontrivialFree, nontrivialFreeBlocks

private theorem unlockBlocks (b : Nat) (inside : b < 9) :
    GuardedBlock (List.getD Fn.__unlock.instrs_from0 b (Fn.__unlock.instrs_b0 place___unlock)) := by
  have checked : ∀ j : Fin 9, (([2] : List Nat).contains j.val || quick (List.getD Fn.__unlock.instrs_from0 j.val (Fn.__unlock.instrs_b0 place___unlock))) = true := by decide +kernel
  by_cases h2 : b = 2
  · subst b; exact unlock2
  apply quick_sound
  have row := checked ⟨b,inside⟩
  simpa [List.contains_cons,h2] using row

theorem symbolUnlock : Symbol "__unlock" := by
  check_symbol "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.instrs_from0 Fn.__unlock.blocks_past Fn.__unlock.instrs_b0
    9 decodeUnlock, unlockBlocks

theorem symbolErrnoLocation : Symbol "__errno_location" := by
  check_symbol "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.instrs_from0 Fn.__errno_location.blocks_past Fn.__errno_location.instrs_b0
    1 decodeErrnoLocation, (quickBlocks (n := 1) (blocks := Fn.__errno_location.instrs_from0)
      (first := Fn.__errno_location.instrs_b0 place___errno_location) (by decide +kernel))

theorem symbolMunmap : Symbol "__munmap" := by
  check_symbol "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.instrs_from0 Fn.__munmap.blocks_past Fn.__munmap.instrs_b0
    5 decodeMunmap, (quickBlocks (n := 5) (blocks := Fn.__munmap.instrs_from0)
      (first := Fn.__munmap.instrs_b0 place___munmap) (by decide +kernel))

theorem symbolVmWait : Symbol "__vm_wait" := by
  check_symbol "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.instrs_from0 Fn.__vm_wait.blocks_past Fn.__vm_wait.instrs_b0
    1 decodeVmWait, (quickBlocks (n := 1) (blocks := Fn.__vm_wait.instrs_from0)
      (first := Fn.__vm_wait.instrs_b0 place___vm_wait) (by decide +kernel))

theorem symbolSyscallRet : Symbol "__syscall_ret" := by
  check_symbol "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.instrs_from0 Fn.__syscall_ret.blocks_past Fn.__syscall_ret.instrs_b0
    4 decodeSyscallRet, (quickBlocks (n := 4) (blocks := Fn.__syscall_ret.instrs_from0)
      (first := Fn.__syscall_ret.instrs_b0 place___syscall_ret) (by decide +kernel))

private theorem lockBlocks (b : Nat) (inside : b < 20) :
    GuardedBlock (List.getD Fn.__lock.instrs_from0 b (Fn.__lock.instrs_b0 place___lock)) := by
  have checked : ∀ j : Fin 20, (([1,6,10,12] : List Nat).contains j.val || quick (List.getD Fn.__lock.instrs_from0 j.val (Fn.__lock.instrs_b0 place___lock))) = true := by decide +kernel
  by_cases h1 : b = 1
  · subst b; exact lock1
  by_cases h6 : b = 6
  · subst b; exact lock6
  by_cases h10 : b = 10
  · subst b; exact lock10
  by_cases h12 : b = 12
  · subst b; exact lock12
  apply quick_sound
  have row := checked ⟨b,inside⟩
  simpa [List.contains_cons,h1,h6,h10,h12] using row

theorem symbolLock : Symbol "__lock" := by
  check_symbol "__lock" Fn.__lock.fn place___lock Fn.__lock.instrs_from0 Fn.__lock.blocks_past Fn.__lock.instrs_b0
    20 decodeLock, lockBlocks

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
