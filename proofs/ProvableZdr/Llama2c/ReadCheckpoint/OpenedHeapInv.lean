import ProvableZdr.Llama2c.ReadCheckpoint.OpenFileImage

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- On a nonnull return the allocation list is exactly the new FILE followed
    by the original list. Its allocator metadata survives FILE initialization,
    the stack stores and the insertion at the empty list head. -/
theorem fopenHeapInv {a tid o rs H top} (h : Fopen.HeapAt a tid o rs H)
    (nz : word o.values 0≠0) (empty : a.old=0)
    (geo : StdioLayout a.E a.tp a.caller.rsp 1120 top)
    (initial : OffHeapRange a.H (windowRange a.caller.rsp 1120 top))
    (win : Window o.store a.caller.rsp 1120 top) :
    HeapInv a.E o.store H ∧ H.allocs=(word o.values 0,allocationBytes)::a.H.allocs := by
  cases h with
  | denied _ _ no => exact (nz no).elim
  | failed _ _ _ _ _ _ _ no => exact (nz no).elim
  | @opened e m v inner mid ans H r saved child _ ended nonzero same store =>
    obtain ⟨args,allocated,A,_,fail|done_⟩ := ended
    · exact (nonzero fail.1).elim
    obtain ⟨ws,fr,ranges⟩ := openedFinishRanges child.sp empty A done_
    rw [store] at win
    rw [same,store]
    have inv : HeapInv a.E allocated.store H := A.heap.inv
    have st := win.of_space fr.space.symm
    have off := foreignOff initial inv geo.stackForeign
    have safe (x : Range) (hx : x∈ws) :
        x.1.toNat+x.2≤Memory.userLimit ∧ ∀ f∈H.fields, NumDisjoint f.range x := by
      rcases ranges x hx with part|rfl|⟨k,lo,hi,rfl⟩
      · have bound := (FileHeap.allocationAccess inv done_.owned).1.1
        change x.1.toNat+x.2≤_ ∧ _
        exact ⟨Nat.le_trans part.2 bound,fun f hf =>
          (NumDisjoint.within part ⟨Nat.le_refl _,Nat.le_refl _⟩ (inv.1.allocsApart _ done_.owned f hf)).symm⟩
      · exact ⟨(geo.headSafe inv).1,(geo.headSafe inv).2.1⟩
      · have slot := HeapHere.offWindow off st (show InWindow a.caller.rsp 1120 top
           (a.caller.rsp-BitVec.ofNat 64 k,8) from ⟨k,by omega,by omega,rfl⟩)
        exact ⟨slot.low,fun _ hf => fieldApart inv.1.layout slot hf⟩
    exact ⟨⟨inv.1,HeapMem.frame inv.2.1 A.heap.inj fr safe,HeapData.of_kept inv.2.2 fr⟩,done_.allocs⟩

end ProvableZdr.Llama2c.ReadCheckpoint
