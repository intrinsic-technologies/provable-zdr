import ProvableZdr.Mallocng.Free.UnmapFrame

/-! The public byte frame and allocation list after a mapped release. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Range Regs NumDisjoint KeptBytes)

theorem mapped_post {Rule c g s mi H v d r value o final J rs} (site : UnmapSite c g s mi H v d r)
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (ptr : s.ptr = word c.call.args 7)
    (trace : HeapTrace c.call.mem.current Rule rs) (out : UnmapResult d r o value)
    (after : AfterRelease c.E H r value J) (back : c.call.Returns final) (store : final.store = o.store)
    (df : final.values[22] = c.call.args[22]) : (freeSpec Rule).post c final rs := by
  obtain ⟨W,kb,pure⟩ := site.ready.frame
  have regs : H.regions = c.H.regions := site.ready.rel.keeps.regions
  have hr : r ∈ c.H.regions := regs ▸ site.member
  have sub (q) (hq : q ∈ J.regions) : q ∈ c.H.regions := regs ▸ after.subset q hq
  have inv := release_heap hp site.ready.inv site.member regs out after site.sp (site_slot site hp)
    ((hp.sys.of_kept kb).space.imp fun _ h => h.1)
  have old := site.ready.rel
  have dataBase : J.dataBase = c.H.dataBase := after.base.trans (ntf_charges old).2
  have allocs : J.allocs = c.H.allocs.filter (·.1 != word c.call.args 7) := by
    rw [after.allocs,ntf_allocs old,allocs_dropUser,ptr]
  have refl (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have writes (w) (hw : w ∈ wrapperWrites d) : ∃ b ∈ scratch c freeScratch, Within w b := by
    rw [site_writes site hp] at hw; rcases List.mem_cons.mp hw with rfl | e
    · exact ⟨_,by simp [scratch],wrapper_sub hp⟩
    · obtain rfl := List.mem_singleton.mp e; exact ⟨_,by simp [scratch],refl _⟩
  have before := HeapFrameW.of_kept (H' := c.H) (W := ownWrites c freeScratch) kb hp.inj hp.sys.files
    (hp.sys.space.imp fun _ h => h.1) (fun w hw => pure_writable hp (pure w hw)) (H := c.H) (by
      intro w hw; rcases pure w hw with a | a | a
      · exact .inl ⟨_,by simp [ownWrites,scratch],a⟩
      · exact .inl ⟨_,List.mem_cons_self,a⟩
      · obtain ⟨q,hq,_,a⟩ := a.region; exact .inr ⟨q,List.mem_append_left _ hq,a⟩)
  have frame := before.then_call (H₂ := J) out.cm (fun x ch => ⟨r,List.mem_append_left _ hr,ch.2⟩)
    (by intro w hw x hit; obtain ⟨b,hb,lo,hi⟩ := writes w hw
        exact .inl ⟨b,List.mem_cons_of_mem _ hb,Nat.le_trans lo hit.1,Nat.lt_of_lt_of_le hit.2 hi⟩)
    (fun q h x hit => ⟨q,List.mem_append_left _ h,hit⟩)
  have bytes (A : List Range) (low : ∀ a ∈ A, a.1.toNat + a.2 ≤ Memory.userLimit)
      (prev : ∀ a ∈ A, ∀ w ∈ W, NumDisjoint a w)
      (off : ∀ a ∈ A, value = 0 → NumDisjoint r.range a)
      (safe : ∀ a ∈ A, ∀ b ∈ scratch c freeScratch, NumDisjoint a b) : BytesKept c.call.mem o.store A := by
    have first := bytes_of_disjoint kb hp.inj low (fun a ha w hw => ⟨(pure_writable hp (pure w hw)).1,prev a ha w hw⟩)
    intro a ha i hi
    have addr := toNat_add_ofNat (low a ha) hi
    apply Eq.trans _ (first a ha i hi)
    apply out.cm.bytes _ (by rw [addr]; have := low a ha; omega)
    · rw [addr]; exact off_range (off a ha) i hi
    · rw [addr]; apply out_byte (a := a) _ i hi
      intro w hw; obtain ⟨b,hb,inside⟩ := writes w hw
      exact NumDisjoint.within (refl _) inside (safe a ha b hb)
  have keep := bytes c.keep (fun a ha => (hp.keepMapped a ha).1) (fun a ha w hw => pure_keep hp ha (pure w hw))
    (fun a ha _ => ((hp.keepApart a ha).1 r hr).symm) (fun a ha => (hp.keepApart a ha).2.2)
  have users : BytesKept c.call.mem o.store J.allocs := by
    have original {a} (ha : a ∈ J.allocs) : a ∈ c.H.allocs := (List.mem_filter.mp (allocs ▸ ha)).1
    refine bytes J.allocs ?_ (fun a ha w hw => pure_alloc hp (original ha) (pure w hw)) ?_ ?_
    · intro a ha; obtain ⟨q,hq,_,_,hi⟩ := after.wf.allocsGroup a ha; exact Nat.le_trans hi (after.wf.regionsLow q hq)
    · intro a ha z; obtain ⟨q,hq,_,lo,hi⟩ := after.wf.allocsGroup a ha
      exact NumDisjoint.within (refl _) ⟨lo,hi⟩ (after.off q hq z)
    · intro a ha b hb; obtain ⟨q,hq,_,lo,hi⟩ := after.wf.allocsGroup a ha
      exact NumDisjoint.within ⟨lo,hi⟩ (refl _) ((hp.scratchApart b (by simp [hb])).2.1 q (sub q hq))
  refine ⟨trace,J,⟨back,store ▸ inv,store ▸ out.inj,store ▸ (returned_words site hp out).1,store ▸ keep,
    store ▸ ⟨frame.mappings,frame.bytes,frame.files,frame.kernel⟩,store ▸ out.inv,dataBase,?_,df ▸ hp.df,(show J.dataPages = c.H.dataPages by
      rw [after.charge]; simp only [HeapState.dataPages,regs,(ntf_charges old).1]; rfl),
    fun z => ⟨(congrArg Ctx.initDone (after.ctx.trans old.keeps.ctx)) ▸ z, sub⟩⟩,allocs,store ▸ users⟩
  intro a ha; rw [store]
  exact ⟨fun q hq => (hp.keepApartAtLeastOne a ha).1 q (sub q hq),AM.cm_readable out.cm (kb.readable (hp.keepMappedAtLeastOne a ha))
    (off_range (fun _ => ((hp.keepApartAtLeastOne a ha).1 r hr).symm))⟩

end ProvableZdr.Mallocng.Free
