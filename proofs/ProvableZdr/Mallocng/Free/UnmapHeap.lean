import ProvableZdr.Mallocng.Free.UnmapEffect
import ProvableZdr.Mallocng.Free.UnmapEntry

/-! Re-establish the concrete and abstract heap on each kernel outcome. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Range NumDisjoint)

structure AfterRelease (E : HeapEnv) (H : HeapState) (r : Region) (value : BitVec 64) (J : HeapState) : Prop where
  wf : HeapWF E J
  fields : J.fields = H.fields
  allocs : J.allocs = H.allocs
  ctx : J.ctx = H.ctx
  base : J.dataBase = H.dataBase
  charge : J.dataPages = H.dataPages
  subset : ∀ q ∈ J.regions, q ∈ H.regions
  off : ∀ q ∈ J.regions, value = 0 → NumDisjoint r.range q.range

theorem after_release {E H r} (wf : HeapWF E H) (member : r ∈ H.regions)
    (removed : HeapWF E (H.unmapGroup r)) (value : BitVec 64) : ∃ J, AfterRelease E H r value J := by
  by_cases z : value = 0
  · have uniq : H.regions.Nodup := wf.regionsDisjoint.imp_of_mem (by
      intro a b ha hb apart eq; subst b
      have positive := wf.regionsPos a ha
      change a.base.toNat + a.len ≤ a.base.toNat ∨ a.base.toNat + a.len ≤ a.base.toNat at apart
      omega)
    exact ⟨H.unmapGroup r,removed,rfl,rfl,rfl,rfl,HeapState.dataPages_unmapGroup member,
      fun _ h => List.mem_of_mem_erase h,fun q h _ => wf.layout.regions_disjoint member
        (List.mem_of_mem_erase h) ((uniq.mem_erase_iff.mp h).1.symm)⟩
  · exact ⟨H,wf,rfl,rfl,rfl,rfl,rfl,fun _ h => h,fun _ _ e => (z e).elim⟩

theorem off_range {v r w} (apart : v = 0 → NumDisjoint r.range w) :
    ∀ i < w.2, ¬ changed v r (w.1.toNat + i) :=
  fun i hi h => off_of_apart (apart h.1) ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩ h.2

theorem out_byte {a : Range} {W : List Range} (apart : ∀ w ∈ W, NumDisjoint a w) :
    ∀ i < a.2, OutsideAll W (a.1.toNat + i) := by
  intro i hi w mem
  have h := apart w mem
  unfold NumDisjoint at h; omega

theorem release_heap {c : HeapCall} {d : Call} {o H J r value}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (inv : HeapInv c.E d.mem H)
    (hr : r ∈ H.regions) (regions : H.regions = c.H.regions) (out : UnmapResult d r o value)
    (after : AfterRelease c.E H r value J) (sp : word d.args 4 = childSP c.call)
    (slot : Musl.errnoSlotOf d.args d.mem = errnoAddr c.tp)
    (present : ∃ sp, d.mem.currentSpace? = some sp) : HeapInv c.E o.store J := by
  have refl (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have hc := inv.1.regionsCtx r hr
  have code (b) (hb : b ∈ c.E.code) : ¬ changed value r b.1.toNat :=
    fun h => inv.1.regionsCode r hr b hb h.2
  have stack := stack_within pre (k := 112) (n := 64) (by decide) (by decide)
  have writes : wrapperWrites d = [unmapStack c.call,(errnoAddr c.tp,4)] := by
    unfold wrapperWrites; rw [frame_at sp,slot]
  have fields (f : Field) (hf : f ∈ J.fields) (w : Range) (mem : w ∈ wrapperWrites d) : NumDisjoint f.range w := by
    rw [writes] at mem; rcases List.mem_cons.mp mem with rfl | e
    · exact (scratch_fields pre inv.1 regions stack).1 f (after.fields ▸ hf)
    · obtain rfl := List.mem_singleton.mp e
      have ap := pre.scratchApart (errnoAddr c.tp,4) (by simp [scratch])
      exact inv.1.layout.apart_fields ap.2.2 ap.1.symm (regions ▸ ap.2.1) f (after.fields ▸ hf)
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

end ProvableZdr.Mallocng.Free
