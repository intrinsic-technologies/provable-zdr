import ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory
import ProvableZdr.Gate.Contracts.Wire.Memory
import ProvableZdr.Gate.Contracts.Wire.ReadyDispatch

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- The kernel may copy any range inside the mapped BSS, including a prefix
or suffix spanning several pages of the REP buffer. -/
theorem bss_read_range {h s a n} (layout : Control.ImageLayout h s)
    (lo : 0x408000 ≤ a) (hi : a + n ≤ 0x554728) :
    ∃ sp, s.external.space? ⟨0⟩ = some sp ∧
      sp.accessiblePrefix s.external.backing .read a n = n := by
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  refine ⟨sp,vm,?_⟩
  by_cases zero : n = 0
  · simp [AddressSpace.accessiblePrefix,zero]
  have scan (last pages : Nat) (start : a ≤ last) (within : last < a+n)
      (count : pages = (a+n-1)/4096 - last/4096 + 1) :
      AddressSpace.accessiblePrefix.go sp s.external.backing .read a n last pages = a+n := by
    induction pages generalizing last with
    | zero => omega
    | succ pages ih =>
      obtain ⟨sp',m,vm',mapped,allowed,allocated⟩ := bss_read_page (addr := last) layout (by omega) (by omega)
      cases Option.some.inj (vm'.symm.trans vm)
      change sp.mapping? (last/4096) = some m at mapped
      simp only [AddressSpace.accessiblePrefix.go,BackingStore.pageSize,mapped,allowed,allocated,Bool.and_self,ite_true]
      by_cases «ends» : a+n ≤ (last/4096+1)*4096
      · have done : pages = 0 := by omega
        rw [done,Nat.min_eq_left «ends»]; rfl
      · rw [Nat.min_eq_right (by omega)]
        apply ih <;> omega
  rw [AddressSpace.accessiblePrefix,ite_eq_right zero,scan a (BackingStore.pagesSpanned a n) (by omega) (by omega) rfl]
  omega

/-- The released buffer covers the largest authorized frame through its last
byte. Both an initial scalar write and a resumed iterator use this mapping. -/
theorem frame_buffer {h e c w pre issued old ch f next b j}
    (inv : Invariant installed h e.before w) (p : PendingSend installed h e c w pre issued old ch f next b j) :
    ∃ sp, e.before.external.space? ⟨0⟩ = some sp ∧
      ∀ offset count, offset+count ≤ f.encode.size →
        sp.accessiblePrefix e.before.external.backing .read (0x5510e1+offset) count = count := by
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  refine ⟨sp,vm,?_⟩
  intro offset count limit
  have maxBody := public_frame_bound p.prepared.authorized.public
  have size := wire_size f
  obtain ⟨_,other,full⟩ := bss_read_range (a := 0x5510e1+offset) (n := count) layout (by omega) (by omega)
  cases Option.some.inj (other.symm.trans vm)
  exact full

/-- The actual scalar iterator starts at the whole frame in the user range,
below the kernel's read/write count limit. -/
theorem frame_iterator {h e c w pre issued old ch f next b j}
    (p : PendingSend installed h e c w pre issued old ch f next b j) (entry : DescriptorEntry) (file : OpenFile) :
    let it := writeIterator c.args entry file
    it.remaining = f.encode.size ∧ it.buffers = [⟨0x5510e1,f.encode.size⟩] ∧
      AddressSpace.isUserRange c.args.arg2.toNat c.args.arg3.toNat = true := by
  have maxBody := public_frame_bound p.prepared.authorized.public
  have size := wire_size f
  have len : c.args.arg3.toNat = f.encode.size := by rw [p.args.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have count : min c.args.arg3.toNat Syscalls.Files.maxRwCount = f.encode.size := by
    rw [len,Nat.min_eq_left (by change f.encode.size ≤ 2147479552; omega)]
  refine ⟨count,?_,?_⟩
  · change [UserBuffer.mk c.args.arg2.toNat (min c.args.arg3.toNat _)] = _
    rw [p.args.1,count]; rfl
  · rw [p.args.1,len]
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by decide,by change f.encode.size ≤ 140737488351232 - 0x5510e1; omega⟩

end ProvableZdr.Gate.Contracts.Wire
