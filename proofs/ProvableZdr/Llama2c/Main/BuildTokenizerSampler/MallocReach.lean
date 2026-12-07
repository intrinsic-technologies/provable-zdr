import ProvableZdr.Llama2c.Img.Image
import ProvableZdr.Linux.Decode
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureCertificate

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def blockCount : Sym → Nat
  | "malloc" => 1
  | "__errno_location" => 1
  | "__libc_malloc_impl" => 72
  | "__lock" => 20
  | "__malloc_alloc_meta" => 47
  | "__mmap" => 16
  | "__mprotect" => 4
  | "__munmap" => 5
  | "__syscall_ret" => 4
  | "__unlock" => 9
  | "__vm_wait" => 1
  | "alloc_slot" => 137
  | "memcpy" => 8
  | _ => 0

/-- Once the wrapper's jump has executed, even a recursive allocation stays
inside the implementation and cannot revisit the exported malloc entry. -/
def afterCount (f : Sym) := if f = "malloc" then 0 else blockCount f

private def localTarget : Target → Bool
  | .local _ => true
  | _ => false

private def localContinuations : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => localContinuations next
  | _, .terminate (.call _ k) | _, .terminate (.switchCall _ _ k) => localTarget k.target
  | _, .terminate _ => true

def targets (f : Sym) {n : Nat} (body : Body KernelData n) : Bool :=
  (ClosureCertificate.targets blockCount f body && ClosureCertificate.targets afterCount f body) &&
    localContinuations body

def ordinaryPC (pc : BitVec 64) : Bool :=
  pc != 0x40639d && pc != 0x406040 && pc != 0x406127 && pc != 0x401040

def pcOK (f : Sym) (pc : BitVec 64) : Bool :=
  if f = "malloc" then pc == 0x40639d else ordinaryPC pc

structure Checked (f : Sym) (e : Entry KernelData) : Prop where
  present : ∀ b < blockCount f, ((e.fn.ir e.place).blocks b).isSome = true
  edges : ∀ {b body}, (e.fn.ir e.place).blocks b = some body → targets f body = true
  pc : ∀ i, pcOK f (e.place.pc e.fn.code i) = true

private theorem checked (f : Sym) (e : Entry KernelData)
    (past : ∀ b, blockCount f ≤ b → (e.fn.ir e.place).blocks b = none)
    (blocks : ∀ i : Fin (blockCount f), ((e.fn.ir e.place).blocks i.val).any (targets f) = true)
    (offsets : (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
      (fun k => pcOK f (e.place.base + BitVec.ofNat 64 k)) = true) : Checked f e := by
  constructor
  · intro b lt
    have someBlock := blocks ⟨b,lt⟩
    change ((e.fn.ir e.place).blocks b).any (targets f) = true at someBlock
    cases h : (e.fn.ir e.place).blocks b with
    | none => simp [h] at someBlock
    | some _ => rfl
  · intro b body found
    have lt : b < blockCount f := by
      apply Nat.lt_of_not_ge
      intro beyond
      rw [past b beyond] at found
      contradiction
    simpa only [found, Option.any_some] using blocks ⟨b,lt⟩
  · intro i
    exact List.all_eq_true.mp offsets _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))

theorem inMalloc : Checked "malloc" ⟨Fn.malloc.fn,place_malloc⟩ :=
  checked _ _ (Fn.malloc.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inErrnoLocation : Checked "__errno_location" ⟨Fn.__errno_location.fn,place___errno_location⟩ :=
  checked _ _ (Fn.__errno_location.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inLibcMallocImpl : Checked "__libc_malloc_impl" ⟨Fn.__libc_malloc_impl.fn,place___libc_malloc_impl⟩ :=
  checked _ _ (Fn.__libc_malloc_impl.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inLock : Checked "__lock" ⟨Fn.__lock.fn,place___lock⟩ :=
  checked _ _ (Fn.__lock.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inMallocAllocMeta : Checked "__malloc_alloc_meta" ⟨Fn.__malloc_alloc_meta.fn,place___malloc_alloc_meta⟩ :=
  checked _ _ (Fn.__malloc_alloc_meta.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inMmap : Checked "__mmap" ⟨Fn.__mmap.fn,place___mmap⟩ :=
  checked _ _ (Fn.__mmap.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inMprotect : Checked "__mprotect" ⟨Fn.__mprotect.fn,place___mprotect⟩ :=
  checked _ _ (Fn.__mprotect.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inMunmap : Checked "__munmap" ⟨Fn.__munmap.fn,place___munmap⟩ :=
  checked _ _ (Fn.__munmap.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inSyscallRet : Checked "__syscall_ret" ⟨Fn.__syscall_ret.fn,place___syscall_ret⟩ :=
  checked _ _ (Fn.__syscall_ret.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inUnlock : Checked "__unlock" ⟨Fn.__unlock.fn,place___unlock⟩ :=
  checked _ _ (Fn.__unlock.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inVmWait : Checked "__vm_wait" ⟨Fn.__vm_wait.fn,place___vm_wait⟩ :=
  checked _ _ (Fn.__vm_wait.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inAllocSlot : Checked "alloc_slot" ⟨Fn.alloc_slot.fn,place_alloc_slot⟩ :=
  checked _ _ (Fn.alloc_slot.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem inMemcpy : Checked "memcpy" ⟨Fn.memcpy.fn,place_memcpy⟩ :=
  checked _ _ (Fn.memcpy.blocks_past _) (by decide +kernel) (by decide +kernel)

local macro "linked_malloc" sym:str fn:ident place:ident checked:ident : tactic => `(tactic|
  exact ⟨_, Image.ofList_entry (code := code) namesNodup (e := ⟨$fn,$place⟩)
    (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl, $checked⟩)

/-- Look up the checked body in the same linked image used by the physical VM. -/
theorem registered (f : Sym) (member : 0 < blockCount f) :
    ∃ e, image.entry f = some e ∧ Checked f e := by
  by_cases eqn : f = "malloc"
  · subst f; linked_malloc "malloc" Fn.malloc.fn place_malloc inMalloc
  by_cases eqn : f = "__errno_location"
  · subst f; linked_malloc "__errno_location" Fn.__errno_location.fn place___errno_location inErrnoLocation
  by_cases eqn : f = "__libc_malloc_impl"
  · subst f; linked_malloc "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl inLibcMallocImpl
  by_cases eqn : f = "__lock"
  · subst f; linked_malloc "__lock" Fn.__lock.fn place___lock inLock
  by_cases eqn : f = "__malloc_alloc_meta"
  · subst f; linked_malloc "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta inMallocAllocMeta
  by_cases eqn : f = "__mmap"
  · subst f; linked_malloc "__mmap" Fn.__mmap.fn place___mmap inMmap
  by_cases eqn : f = "__mprotect"
  · subst f; linked_malloc "__mprotect" Fn.__mprotect.fn place___mprotect inMprotect
  by_cases eqn : f = "__munmap"
  · subst f; linked_malloc "__munmap" Fn.__munmap.fn place___munmap inMunmap
  by_cases eqn : f = "__syscall_ret"
  · subst f; linked_malloc "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret inSyscallRet
  by_cases eqn : f = "__unlock"
  · subst f; linked_malloc "__unlock" Fn.__unlock.fn place___unlock inUnlock
  by_cases eqn : f = "__vm_wait"
  · subst f; linked_malloc "__vm_wait" Fn.__vm_wait.fn place___vm_wait inVmWait
  by_cases eqn : f = "alloc_slot"
  · subst f; linked_malloc "alloc_slot" Fn.alloc_slot.fn place_alloc_slot inAllocSlot
  by_cases eqn : f = "memcpy"
  · subst f; linked_malloc "memcpy" Fn.memcpy.fn place_memcpy inMemcpy
  simp_all [blockCount]

/-- The physical closure transport consumes the same target and PC checks. -/
def certificate : ClosureCertificate where
  count := blockCount
  userPC f pc := pcOK f pc = true
  blocks mem lookup b body found := by
    obtain ⟨e,atName,check⟩ := registered _ mem
    cases Option.some.inj (atName.symm.trans lookup)
    have facts := check.edges found
    simp only [targets,Bool.and_eq_true] at facts
    exact facts.1.1
  addresses mem lookup i := by
    obtain ⟨e,atName,check⟩ := registered _ mem
    cases Option.some.inj (atName.symm.trans lookup)
    exact check.pc i

private theorem afterMember {f} (mem : 0 < afterCount f) :
    f ≠ "malloc" ∧ 0 < blockCount f := by
  by_cases wrapper : f = "malloc"
  · simp [afterCount,wrapper] at mem
  · exact ⟨wrapper,by simpa only [afterCount,ite_eq_right wrapper] using mem⟩

/-- D's wrapper-identity theorem uses the closure after malloc's tail jump. -/
def afterWrapper : ClosureCertificate where
  count := afterCount
  userPC _ pc := ordinaryPC pc = true
  blocks mem lookup b body found := by
    obtain ⟨_,member⟩ := afterMember mem
    obtain ⟨e,atName,check⟩ := registered _ member
    cases Option.some.inj (atName.symm.trans lookup)
    have facts := check.edges found
    simp only [targets,Bool.and_eq_true] at facts
    exact facts.1.2
  addresses mem lookup i := by
    obtain ⟨away,member⟩ := afterMember mem
    obtain ⟨e,atName,check⟩ := registered _ member
    cases Option.some.inj (atName.symm.trans lookup)
    simpa only [pcOK,ite_eq_right away] using check.pc i

theorem afterOutside {name addr} (_ : afterWrapper.Member name) (pc : afterWrapper.userPC name addr) :
    addr ≠ 0x40639d := by
  change ordinaryPC addr = true at pc
  simp only [ordinaryPC,Bool.and_eq_true,bne_iff_ne] at pc
  exact pc.1.1.1

theorem pendingPC (s : KernelState) (tid : Tid) (task : Task) (bits : List Bool)
    (setup : s.IA32_LSTAR = Machine.syscallEntry) :
    (Machine.ThreadContext.capture (LinuxUserProofs.Syscall.pending s tid task bits)).RIP = Machine.syscallEntry := setup

theorem kernelEntryOrdinary : ordinaryPC Machine.syscallEntry = true := by decide

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach
