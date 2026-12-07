import LinuxUserProofs.Instructions.Syscall
import ProvableZdr.Llama2c.Img.Link
import ProvableZdr.Llama2c.Img.Fn.free
import ProvableZdr.Llama2c.Img.Fn.__libc_free
import ProvableZdr.Llama2c.Img.Fn.get_meta
import ProvableZdr.Llama2c.Img.Fn.nontrivial_free
import ProvableZdr.Llama2c.Img.Fn.__unlock
import ProvableZdr.Llama2c.Img.Fn.__errno_location
import ProvableZdr.Llama2c.Img.Fn.__munmap
import ProvableZdr.Llama2c.Img.Fn.__vm_wait
import ProvableZdr.Llama2c.Img.Fn.__syscall_ret
import ProvableZdr.Llama2c.Img.Fn.__lock

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.FreeReach

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img

/-- The direct-call closure of the exported free and the number of registered
    blocks in each function. Local targets, including syscall continuations,
    must land inside the calling function. -/
def blockCount : Sym → Nat
  | "free" => 1
  | "__libc_free" => 39
  | "get_meta" => 28
  | "nontrivial_free" => 68
  | "__unlock" => 9
  | "__errno_location" => 1
  | "__munmap" => 5
  | "__vm_wait" => 1
  | "__syscall_ret" => 4
  | "__lock" => 20
  | _ => 0

private def jump (f : Sym) : Target → Bool
  | .local b => decide (b < blockCount f)
  | .fn g => decide (0 < blockCount g)
  | _ => false

private def call (f : Sym) : Target → Bool
  | .sys | .trap => true
  | t => jump f t

/-- Check every branch and call without evaluating the block's operands. -/
def targets (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => targets f next
  | _, .terminate (.br e) => jump f e.target
  | _, .terminate (.condBr _ left right) => jump f left.target && jump f right.target
  | _, .terminate (.switchBr _ es) => es.all fun e => jump f e.2.target
  | _, .terminate (.switchCall _ es k) => es.all (fun e => call f e.2.target) && jump f k.target
  | _, .terminate (.call e k) => call f e.target && jump f k.target
  | _, .terminate (.ret ..) => true

/-- The three cut PCs excluded from free's native instruction addresses. -/
def ordinaryPC (pc : BitVec 64) : Bool :=
  pc != 0x40639d && pc != 0x406040 && pc != 0x401040

/-- SYSCALL has transferred to LSTAR before the engine records its pending
    phase. Its physical RIP therefore also excludes all three user cut PCs. -/
theorem pendingPC (s : KernelState) (tid : Tid) (task : Task) (bits : List Bool)
    (setup : s.IA32_LSTAR = Machine.syscallEntry) :
    (Machine.ThreadContext.capture (LinuxUserProofs.Syscall.pending s tid task bits)).RIP = Machine.syscallEntry := setup

theorem kernelEntryOrdinary : ordinaryPC Machine.syscallEntry = true := by decide +kernel

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem inFree {b body} (found : (Fn.free.ir place_free).blocks b = some body) :
    targets "free" body = true := by
  have checked : ∀ i : Fin 1, ((Fn.free.ir place_free).blocks i.val).all (targets "free") = true := by decide +kernel
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.free.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inLibcFree {b body} (found : (Fn.__libc_free.ir place___libc_free).blocks b = some body) :
    targets "__libc_free" body = true := by
  have checked : ∀ i : Fin 39, ((Fn.__libc_free.ir place___libc_free).blocks i.val).all (targets "__libc_free") = true := by decide +kernel
  have inside : b < 39 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.__libc_free.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inGetMeta {b body} (found : (Fn.get_meta.ir place_get_meta).blocks b = some body) :
    targets "get_meta" body = true := by
  have checked : ∀ i : Fin 28, ((Fn.get_meta.ir place_get_meta).blocks i.val).all (targets "get_meta") = true := by decide +kernel
  have inside : b < 28 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.get_meta.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inNontrivialFree {b body} (found : (Fn.nontrivial_free.ir place_nontrivial_free).blocks b = some body) :
    targets "nontrivial_free" body = true := by
  have checked : ∀ i : Fin 68, ((Fn.nontrivial_free.ir place_nontrivial_free).blocks i.val).all (targets "nontrivial_free") = true := by decide +kernel
  have inside : b < 68 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.nontrivial_free.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inUnlock {b body} (found : (Fn.__unlock.ir place___unlock).blocks b = some body) :
    targets "__unlock" body = true := by
  have checked : ∀ i : Fin 9, ((Fn.__unlock.ir place___unlock).blocks i.val).all (targets "__unlock") = true := by decide +kernel
  have inside : b < 9 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.__unlock.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inErrnoLocation {b body} (found : (Fn.__errno_location.ir place___errno_location).blocks b = some body) :
    targets "__errno_location" body = true := by
  have checked : ∀ i : Fin 1, ((Fn.__errno_location.ir place___errno_location).blocks i.val).all (targets "__errno_location") = true := by decide +kernel
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.__errno_location.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inMunmap {b body} (found : (Fn.__munmap.ir place___munmap).blocks b = some body) :
    targets "__munmap" body = true := by
  have checked : ∀ i : Fin 5, ((Fn.__munmap.ir place___munmap).blocks i.val).all (targets "__munmap") = true := by decide +kernel
  have inside : b < 5 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.__munmap.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inVmWait {b body} (found : (Fn.__vm_wait.ir place___vm_wait).blocks b = some body) :
    targets "__vm_wait" body = true := by
  have checked : ∀ i : Fin 1, ((Fn.__vm_wait.ir place___vm_wait).blocks i.val).all (targets "__vm_wait") = true := by decide +kernel
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.__vm_wait.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inSyscallRet {b body} (found : (Fn.__syscall_ret.ir place___syscall_ret).blocks b = some body) :
    targets "__syscall_ret" body = true := by
  have checked : ∀ i : Fin 4, ((Fn.__syscall_ret.ir place___syscall_ret).blocks i.val).all (targets "__syscall_ret") = true := by decide +kernel
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.__syscall_ret.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

theorem inLock {b body} (found : (Fn.__lock.ir place___lock).blocks b = some body) :
    targets "__lock" body = true := by
  have checked : ∀ i : Fin 20, ((Fn.__lock.ir place___lock).blocks i.val).all (targets "__lock") = true := by decide +kernel
  have inside : b < 20 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.__lock.blocks_past _ b past] at found
    contradiction
  have atBlock := checked ⟨b, inside⟩
  simpa only [found, Option.all_some] using atBlock

/-- Check the placement plus every offset, including the default for indices
    past the last instruction. This directly matches the VM's PC lookup. -/
private def offsetsSafe (base : BitVec 64) : NatTable → Bool
  | .nil => ordinaryPC base
  | .node v left right =>
    ordinaryPC (base + BitVec.ofNat 64 v) && offsetsSafe base left && offsetsSafe base right

private theorem getSafe {base : BitVec 64} {table : NatTable} (safe : offsetsSafe base table = true)
    (i : Nat) : ordinaryPC (base + BitVec.ofNat 64 (table.get i)) = true := by
  induction table generalizing i with
  | nil => simpa [NatTable.get, offsetsSafe] using safe
  | node v left right ihl ihr =>
    simp only [offsetsSafe, Bool.and_eq_true] at safe
    cases i with
    | zero => exact safe.1.1
    | succ k =>
      simp only [NatTable.get]
      split
      · exact ihl safe.1.2 _
      · exact ihr safe.2 _

/-- Each instruction address in the linked free body excludes the heap and exit entries. -/
theorem pcFree (i : Nat) : ordinaryPC (place_free.pc Fn.free.code i) = true :=
  getSafe (table := Fn.free.code.offsets) (base := place_free.base) (by decide +kernel) i

/-- Each instruction address in the linked __libc_free body excludes the heap and exit entries. -/
theorem pcLibcFree (i : Nat) : ordinaryPC (place___libc_free.pc Fn.__libc_free.code i) = true :=
  getSafe (table := Fn.__libc_free.code.offsets) (base := place___libc_free.base) (by decide +kernel) i

/-- Each instruction address in the linked get_meta body excludes the heap and exit entries. -/
theorem pcGetMeta (i : Nat) : ordinaryPC (place_get_meta.pc Fn.get_meta.code i) = true :=
  getSafe (table := Fn.get_meta.code.offsets) (base := place_get_meta.base) (by decide +kernel) i

/-- Each instruction address in the linked nontrivial_free body excludes the heap and exit entries. -/
theorem pcNontrivialFree (i : Nat) : ordinaryPC (place_nontrivial_free.pc Fn.nontrivial_free.code i) = true :=
  getSafe (table := Fn.nontrivial_free.code.offsets) (base := place_nontrivial_free.base) (by decide +kernel) i

/-- Each instruction address in the linked __unlock body excludes the heap and exit entries. -/
theorem pcUnlock (i : Nat) : ordinaryPC (place___unlock.pc Fn.__unlock.code i) = true :=
  getSafe (table := Fn.__unlock.code.offsets) (base := place___unlock.base) (by decide +kernel) i

/-- Each instruction address in the linked __errno_location body excludes the heap and exit entries. -/
theorem pcErrnoLocation (i : Nat) : ordinaryPC (place___errno_location.pc Fn.__errno_location.code i) = true :=
  getSafe (table := Fn.__errno_location.code.offsets) (base := place___errno_location.base) (by decide +kernel) i

/-- Each instruction address in the linked __munmap body excludes the heap and exit entries. -/
theorem pcMunmap (i : Nat) : ordinaryPC (place___munmap.pc Fn.__munmap.code i) = true :=
  getSafe (table := Fn.__munmap.code.offsets) (base := place___munmap.base) (by decide +kernel) i

/-- Each instruction address in the linked __vm_wait body excludes the heap and exit entries. -/
theorem pcVmWait (i : Nat) : ordinaryPC (place___vm_wait.pc Fn.__vm_wait.code i) = true :=
  getSafe (table := Fn.__vm_wait.code.offsets) (base := place___vm_wait.base) (by decide +kernel) i

/-- Each instruction address in the linked __syscall_ret body excludes the heap and exit entries. -/
theorem pcSyscallRet (i : Nat) : ordinaryPC (place___syscall_ret.pc Fn.__syscall_ret.code i) = true :=
  getSafe (table := Fn.__syscall_ret.code.offsets) (base := place___syscall_ret.base) (by decide +kernel) i

/-- Each instruction address in the linked __lock body excludes the heap and exit entries. -/
theorem pcLock (i : Nat) : ordinaryPC (place___lock.pc Fn.__lock.code i) = true :=
  getSafe (table := Fn.__lock.code.offsets) (base := place___lock.base) (by decide +kernel) i

end ProvableZdr.Mallocng.ScratchDepth.Interior.FreeReach
