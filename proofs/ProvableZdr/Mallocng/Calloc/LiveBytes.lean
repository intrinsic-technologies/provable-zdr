import ProvableZdr.Mallocng.View
import ProvableZdr.Mallocng.GroupGeometry

/-! Distinct live user slots occupy disjoint byte intervals. -/

namespace ProvableZdr.Mallocng.Calloc

open X86 LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

theorem same_key_of_ptr {E H m a b} (inv : HeapInv E m H)
    (ha : a ∈ H.slots) (hb : b ∈ H.slots) (ptr : a.ptr = b.ptr) :
    (a.owner,a.idx) = (b.owner,b.idx) := by
  obtain ⟨g,_,ga,va⟩ := inv.slotView ha
  obtain ⟨h,_,hb',vb⟩ := inv.slotView hb
  have hdr : a.hdr = b.hdr := va.hdr3.2.symm.trans (ptr ▸ vb.hdr3.2)
  have bits : BitVec.ofNat 16 a.offset = BitVec.ofNat 16 b.offset := va.hdr2.2.symm.trans (ptr ▸ vb.hdr2.2)
  have off := congrArg BitVec.toNat bits
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt va.offsetLt,Nat.mod_eq_of_lt vb.offsetLt] at off
  have base : g.group = h.group := by have eq := va.base.symm.trans (ptr.trans vb.base); rw [off] at eq; bv_omega
  exact Prod.ext (ga.symm.trans (va.backPtr.2.symm.trans (base ▸ vb.backPtr.2) |>.trans hb'))
    (va.idxEq.symm.trans (hdr ▸ vb.idxEq))

theorem alloc_before {E H m a b} {n : Nat} (inv : HeapInv E m H)
    (user : (a,n) ∈ H.allocs) (hb : b ∈ H.slots) (before : a.toNat < b.ptr.toNat) :
    a.toNat + n ≤ b.ptr.toNat := by
  obtain ⟨g,hg,_,geom⟩ := inv.1.slotOk b hb
  have ptr := geom.ptrNat inv.1 hg
  have apart := inv.1.allocsApart (a,n) user ⟨b.ptr - 2,2,BitVec.ofNat 64 b.offset⟩
    (HeapState.mem_fields_slot hb (by simp [HeapState.slotFieldsOf]))
  have sub : (b.ptr - 2).toNat = b.ptr.toNat - 2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2 ≤ b.ptr.toNat)
  change a.toNat + n ≤ (b.ptr - 2).toNat ∨ (b.ptr - 2).toNat + 2 ≤ a.toNat at apart
  omega

theorem allocs_disjoint {E H m} (inv : HeapInv E m H) : H.allocs.Pairwise NumDisjoint := by
  unfold HeapState.allocs
  apply List.pairwise_filterMap.mpr
  have keys : H.slots.Pairwise (fun a b => (a.owner,a.idx) ≠ (b.owner,b.idx)) :=
    List.pairwise_map.mp inv.1.slotKeys
  apply keys.imp_of_mem
  intro a b ha hb diff x hx y hy
  cases oa : a.occ with
  | group _ => simp [oa] at hx
  | user n =>
    cases ob : b.occ with
    | group _ => simp [ob] at hy
    | user k =>
      simp [oa] at hx; simp [ob] at hy; subst x; subst y
      have au : (a.ptr,n) ∈ H.allocs := List.mem_filterMap.mpr ⟨a,ha,by simp [oa]⟩
      have bu : (b.ptr,k) ∈ H.allocs := List.mem_filterMap.mpr ⟨b,hb,by simp [ob]⟩
      have ne : a.ptr.toNat ≠ b.ptr.toNat := fun eq => diff (same_key_of_ptr inv ha hb (BitVec.eq_of_toNat_eq eq))
      exact (Nat.lt_or_gt_of_ne ne).elim (fun lt => Or.inl (alloc_before inv au hb lt)) (fun gt => Or.inr (alloc_before inv bu ha gt))

theorem new_user_apart {E} {H H' : HeapState} {m p n} (inv : HeapInv E m H') (new_ : H'.allocs = (p,n)::H.allocs) :
    ∀ a ∈ H.allocs, NumDisjoint (p,n) a :=
  List.pairwise_cons.mp (new_ ▸ allocs_disjoint inv) |>.1

end ProvableZdr.Mallocng.Calloc
