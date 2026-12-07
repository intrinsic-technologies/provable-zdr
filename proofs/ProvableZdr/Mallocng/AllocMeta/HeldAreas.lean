import ProvableZdr.Mallocng.AllocMeta.Area
import ProvableZdr.Mallocng.AllocMeta.Dequeue
import ProvableZdr.Mallocng.AllocMeta.Spec

namespace ProvableZdr.Mallocng

theorem issued_of_same {H J : HeapState} {a : BitVec 64} (h : H.Issued a)
    (areas : J.areas = H.areas) (count : J.ctx.availMetaCount ≤ H.ctx.availMetaCount) : J.Issued a := by
  obtain ⟨A,hA,k,hk,eq,bound⟩ := h
  refine ⟨A,areas ▸ hA,k,hk,eq, fun atTail => ?_⟩
  have old : A = H.tail := by simpa only [HeapState.tail,areas] using atTail
  have := bound old
  omega

theorem issueAvail_preserves {H : HeapState} {a} (h : H.Issued a) : (issueAvail H).Issued a :=
  issued_of_same h rfl (by change H.ctx.availMetaCount - 1 ≤ _; omega)

theorem issueAvail_holds {E H J} (wf : HeapWF E J) (pos : 0 < J.ctx.availMetaCount)
    (areas : J.areas = H.areas) (count : J.ctx.availMetaCount ≤ H.ctx.availMetaCount) :
    HoldsIssued H (issueAvail J) J.ctx.availMeta := by
  intro a issued _
  have prev := issued_of_same issued areas count
  exact ⟨issueAvail_preserves prev, fun _ eq => availMeta_unissued wf pos (eq ▸ prev)⟩

theorem dequeueFree_holds {H J : HeapState} {r : BitVec 64}
    (areas : J.areas = H.areas) (count : J.ctx.availMetaCount ≤ H.ctx.availMetaCount) (wasFree : r ∈ H.freeAddrs) :
    HoldsIssued H (dequeueFree J) r := by
  intro a issued held
  rw [dequeueFree_eq]
  exact ⟨issued_of_same issued areas count, fun _ eq => held (eq ▸ wasFree)⟩

theorem fullArea_holds {H J : HeapState} (areas : J.areas = H.areas) (full : J.ctx.availMetaCount = 0) :
    HoldsIssued H J 0 := by
  intro a issued _
  exact ⟨issued_of_same issued areas (full ▸ Nat.zero_le _), fun hz => (hz rfl).elim⟩

theorem linkArea_holds {E H J} {p areas' brk' : BitVec 64} {regs cnt}
    (wf : HeapWF E (linkArea J p regs cnt areas' brk')) (areas : J.areas = H.areas) :
    HoldsIssued H (issueAvail (linkArea J p regs cnt areas' brk')) (p + BitVec.ofNat 64 areaHeader) := by
  let Y := linkArea J p regs cnt areas' brk'
  have nodup : (J.areas ++ [p]).Nodup := wf.areasNodup
  have fresh : p ∉ J.areas := fun member => (List.nodup_append.mp nodup).2.2 _ member _ List.mem_cons_self rfl
  intro a issued _
  obtain ⟨A,hA,k,hk,eq,_⟩ := issued
  have mem : A ∈ J.areas := areas ▸ hA
  have prev : Y.Issued a := ⟨A,List.mem_append_left _ mem,k,hk,eq,fun tail => by
    rw [linkArea_tail] at tail; exact (fresh (tail ▸ mem)).elim⟩
  refine ⟨issueAvail_preserves prev,fun _ eq => availMeta_unissued wf (by decide : 0 < areaSlots) ?_⟩
  change Y.Issued (p + BitVec.ofNat 64 areaHeader)
  rwa [← eq]

end ProvableZdr.Mallocng
