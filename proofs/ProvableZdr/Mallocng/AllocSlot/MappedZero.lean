import ProvableZdr.Mallocng.AllocSlot.GroupMmap
import ProvableZdr.Mallocng.AllocSlot.GroupBacking

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c.Basic.Space (Outside RegionsOk)

/-- The anonymous pages of a successful group mmap supply all zero sentinels
at construction, even for a singleton whose stride is its entire mapping. -/
theorem mapped_zero_boundaries {m : KernelData} {t : Task} {sp : AddressSpace}
    (cur : m.currentTask?=some t) (found : m.space? t.space=some sp) (ok : RegionsOk sp)
    {g : Meta} (pages : Nat) (al : g.group.toNat % 4096=0)
    (low : g.group.toNat+pages*4096≤Memory.userLimit) (fits : 16+g.stride*(g.lastIdx+1)≤pages*4096)
    {i : Nat} (idx : i≤g.lastIdx+1) :
    Field.Holds (m.mapFreshPages t.space (g.group.toNat/4096) pages ⟨true,true,false⟩) ⟨g.slotStart i-4,1,0⟩ := by
  let p := g.slotStart i-4
  let start := g.group.toNat/4096
  have position : p.toNat=g.group.toNat+12+g.stride*i := sentinelNat (by change g.group.toNat+(16+g.stride*(g.lastIdx+1))≤_; omega) idx
  have limit := Nat.mul_le_mul_left g.stride idx
  have inside : ¬Outside start pages p.toNat := by
    unfold Outside start BackingStore.pageSize; omega
  have pLow : p.toNat+1≤Memory.userLimit := by omega
  have r : Readable (m.mapFreshPages t.space start pages ⟨true,true,false⟩) p 1 :=
    ProvableZdr.Llama2c.Basic.Space.fresh_readable cur found ok start pages _ rfl pLow (fun j h => by
      have z : j=0 := by omega
      simpa [z] using inside)
  have byte := ProvableZdr.Llama2c.Basic.Space.fresh_byte cur found ok start pages (⟨true,true,false⟩:AddressSpace.Permissions) (a:=p) (by omega) inside
  refine ⟨r,?_⟩
  change memLoad _ p 8=0
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  have z : j=0 := by omega
  subst j
  exact (show memByte _ (p+BitVec.ofNat 64 0)=memByte _ p by rw [show p+BitVec.ofNat 64 0=p by simp]).trans
    (byte.trans (by decide))

end ProvableZdr.Mallocng.AllocSlot
