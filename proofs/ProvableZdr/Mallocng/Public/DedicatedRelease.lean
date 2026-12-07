import ProvableZdr.Mallocng.ScratchDepth.DedicatedUnmap
import ProvableZdr.Mallocng.Public.DedicatedUnmap
import ProvableZdr.Mallocng.Public.RoundedUnmap
import ProvableZdr.Mallocng.Free.UnmapHeap

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint)
open Free (InRegion off_of_apart changed AfterRelease UnmapResult off_range out_byte)

/-- A refused unmap leaves the pending group in the region list. A successful
unmap erases precisely that region and retains mallocng's cumulative page charge. -/
theorem release_choice {E H r} (wf : HeapWF E H) (member : r ∈ H.regions) (pending : r.kind=.group 0)
    (value : BitVec 64) : ∃ J, AfterRelease E H r value J ∧
      ∀ q∈H.regions, q∈J.regions ∨ (q=r ∧ value=0) := by
  have removed := wf.unmapGroup pending (fun hz => (wf.layout.meta_ne_zero (List.mem_append_left _ hz)) rfl)
  by_cases z : value = 0
  · have uniq : H.regions.Nodup := wf.regionsDisjoint.imp_of_mem (by
      intro a b ha hb apart eq; subst b
      have positive := wf.regionsPos a ha
      change a.base.toNat + a.len ≤ a.base.toNat ∨ a.base.toNat + a.len ≤ a.base.toNat at apart
      omega)
    refine ⟨H.unmapGroup r,⟨removed,rfl,rfl,rfl,rfl,HeapState.dataPages_unmapGroup member,
      fun _ h => List.mem_of_mem_erase h,fun q h _ => wf.layout.regions_disjoint member
        (List.mem_of_mem_erase h) ((uniq.mem_erase_iff.mp h).1.symm)⟩,?_⟩
    intro q h; by_cases eq : q=r
    · exact .inr ⟨eq,z⟩
    · exact .inl ((List.mem_erase_of_ne eq).mpr h)
  · exact ⟨H,⟨wf,rfl,rfl,rfl,rfl,rfl,fun _ h => h,fun _ _ e => (z e).elim⟩,fun _ hr => .inl hr⟩

theorem release_inv {E H J r value} {d : Call} {o} (inv : HeapInv E d.mem H)
    (hr : r∈H.regions) (out : UnmapResult d r o value) (after : AfterRelease E H r value J)
    (present : ∃ sp, d.mem.currentSpace?=some sp)
    (fields : ∀ f∈J.fields, ∀ w∈Free.wrapperWrites d, NumDisjoint f.range w) : HeapInv E o.store J := by
  have hc := inv.1.regionsCtx r hr
  have refl (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have code (b) (hb : b∈E.code) : ¬changed value r b.1.toNat := fun h => inv.1.regionsCode r hr b hb h.2
  have fieldOff (f : Field) (hf : f ∈ J.fields) (z : value = 0) : NumDisjoint r.range f.range := by
    rcases after.wf.layout.field_zone hf with static | ctx | ⟨q,hq,sub⟩
    · exact inv.1.staticApart r hr f static
    · exact NumDisjoint.within (refl _) ctx hc
    · exact NumDisjoint.within (refl _) sub (after.off q hq z)
  refine ⟨after.wf,⟨fun f hf => AM.cm_holds out.cm (inv.2.1.fields f (after.fields ▸ hf))
    (off_range (fieldOff f hf)) (out_byte (fields f hf)),?_,?_⟩,?_⟩
  · intro q hq rw
    have old := inv.2.1.rw q (after.subset q hq) rw
    have off := off_range (after.off q hq)
    exact ⟨AM.cm_readable out.cm old.1 off,AM.writable_through out.cm old.2 off code⟩
  · have off := off_range (v := value) (fun _ => hc)
    exact ⟨AM.cm_readable out.cm inv.2.1.ctxRW.1 off,AM.writable_through out.cm inv.2.1.ctxRW.2 off code⟩
  obtain ⟨before,oldSp⟩ := present
  obtain ⟨afterSp,newSp,brk,budget⟩ := out.pages
  have map (q) (hq : q ∈ J.regions) (x : Nat) (h₁ : q.base.toNat ≤ x) (h₂ : x < q.base.toNat + q.len) :=
    out.cm.maps x (fun h => off_of_apart (after.off q hq h.1) ⟨h₁,h₂⟩ h.2)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [after.base,after.charge]; simpa only [Memory.space,newSp,Option.getD_some] using Nat.le_trans budget inv.2.2.budget
  · intro q hq x lo hi p off loc
    rw [out.cm.files.1]; apply inv.2.2.noFile q (after.subset q hq) x lo hi p off
    simpa only [Memory.location,AddressSpace.resolve,map q hq x lo hi] using loc
  · intro q hq x lo hi; rw [map q hq x lo hi]; exact inv.2.2.regionsAnon q (after.subset q hq) x lo hi
  · intro a ha
    obtain ⟨pos,mapped⟩ := inv.2.2.foreignMapped a ha
    exact ⟨pos,fun i hi => by rw [out.cm.maps _ (off_range (fun _ => inv.1.regionsForeign r hr a ha) i hi)]; exact mapped i hi⟩
  · intro space eq
    have id := Option.some.inj (eq.symm.trans newSp)
    subst space; rw [brk,after.ctx]
    simpa only [Memory.space,oldSp,Option.getD_some] using inv.2.2.brk before oldSp

/-- A region created and later removed within one malloc call belongs to
neither endpoint. Its addresses have the same absent mapping and zero byte at both. -/
theorem release_frame {c : HeapCall} {H J r value} {d : Call} {o}
    (before : HeapFrameW c.H (ownWrites c) c.call.mem d.mem H)
    (out : UnmapResult d r o value) (member : r∈H.regions)
    (cover : ∀ q∈H.regions, q∈J.regions ∨ (q=r ∧ value=0))
    (initial : ∀ x, InRegion r x → (Memory.space c.call.mem).mappingAt? x=none)
    (removed : value=0 → ∀ x, InRegion r x → (Memory.space o.store).mappingAt? x=none)
    (writes : ∀ w∈Free.wrapperWrites d, ∃ b∈ownWrites c, Within w b) :
    HeapFrameW c.H (ownWrites c) c.call.mem o.store J :=
  ScratchDepth.released_frame before out member cover initial removed writes

end ProvableZdr.Mallocng.Malloc.Public
