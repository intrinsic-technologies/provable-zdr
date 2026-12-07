import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation

namespace ProvableZdr.Llama2c.Musl.Stdio.FileHeap
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

private theorem userHeader {m H p n} (owned : owns H m p n) : ∃ f∈H.fields, f.addr=p-2 ∧ f.width=2 := by
  obtain ⟨s,hs,member⟩ := List.mem_filterMap.mp owned
  cases occ : s.occ with
  | group => rw [occ] at member; contradiction
  | user => rw [occ] at member; cases member
            exact ⟨_,HeapState.mem_fields_slot hs (by simp [HeapState.slotFieldsOf]; exact Or.inr (Or.inr rfl)),rfl,rfl⟩

/-- Two different live malloc pointers have disjoint numeric byte ranges.
The two-byte slot offset immediately before the higher pointer is protected
allocator metadata. Both pointers have the checked 16-byte alignment. -/
theorem allocationApart {E m H p q n k} (inv : HeapInv E m H) (x : owns H m p n) (y : owns H m q k) (ne : p≠q) :
    NumDisjoint (p,n) (q,k) := by
  have left {a b len cap} (one : owns H m a len) (two : owns H m b cap) (lt : a.toNat<b.toNat) : a.toNat+len≤b.toNat := by
    obtain ⟨f,mem,addr,width⟩ := userHeader two
    have sep := inv.1.allocsApart _ one f mem
    have aa := allocationAligned inv one
    have bb := allocationAligned inv two
    have base : 2≤b.toNat := by omega
    have pb : (b-2).toNat=b.toNat-2 := by bv_omega
    change a.toNat+len≤f.addr.toNat ∨ f.addr.toNat+f.width≤a.toNat at sep
    rw [addr,width,pb] at sep; omega
  have diff : p.toNat≠q.toNat := fun same => ne (BitVec.eq_of_toNat_eq same)
  change p.toNat+n≤q.toNat ∨ q.toNat+k≤p.toNat
  by_cases order : p.toNat<q.toNat
  · exact .inl (left x y order)
  · exact .inr (left y x (by omega))

end ProvableZdr.Llama2c.Musl.Stdio.FileHeap
