import ProvableZdr.Mallocng.AllocSlot.BoundaryFields

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (KeptBytes)

/-- Storing the byte already present preserves all readable addresses and every
backing cell, including aliases. The kernel may change its backing representation. -/
theorem storeSameByte {m : KernelData} {a : BitVec 64} {v : BitVec 8} {code : CodeMap}
    (wr : Writable code m a 1) (old : memLoad m a 8=v) : KeptBytes m (memStore m a v) [] := by
  let m' := memStore m a v
  have k : KeptBytes m m' [(a,1)] := .store _ _ _
  have low : a.toNat < Memory.userLimit := by have := wr.1; omega
  have load : memLoad m' a 8 = memLoad m a 8 :=
    (memLoad_memStore_kernel code m a (by decide) (by decide) v wr).trans old.symm
  have same : memByte m' a = memByte m a := by
    simpa using memByte_of_memLoad_eq load 0 (by decide)
  rw [memByte_kernel m' a low,memByte_kernel m a low,k.space] at same
  have cells (p o : Nat) (ho : o < BackingStore.pageSize) : m'.backing.read p o = m.backing.read p o := by
    by_cases loc : Memory.location (Memory.space m) a.toNat = some (p,o)
    · simpa [Memory.byte,loc] using same
    · apply k.cells p o ho
      intro w hw j hj
      obtain rfl := List.mem_singleton.mp hw
      have : j=0 := by dsimp only at hj; omega
      simpa [this] using loc
  refine ⟨k.eq,?_,k.nextPage,fun p o ho _ => cells p o ho⟩
  intro x hx _
  rw [memByte_kernel m' x hx,memByte_kernel m x hx,k.space]
  unfold Memory.byte
  split
  next p o loc =>
    have := Memory.location_offset _ _ _ _ loc
    exact cells p o this
  next => rfl

end ProvableZdr.Mallocng.AllocSlot
