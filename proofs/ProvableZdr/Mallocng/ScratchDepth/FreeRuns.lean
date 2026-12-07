import ProvableZdr.Mallocng.ScratchDepth.FreePost

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs KeptBytes ExecWithin StepsLe)

private theorem fast_mapped_run {Rule} {c : HeapCall} {g s n} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (bound : BoundaryApart c)
    (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots) (owner : s.owner = g.addr)
    (geom : SlotGeom g s) (live : s.occ = .user n) (ptr : word c.call.args 7 = s.ptr)
    (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr) (fast : fastCase g s.idx) :
    ∃ o, ExecWithin image 231 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) o ∧
      (mappedFreePagesSpec Rule).post c o [] := by
  obtain ⟨v, start, inv, fv, mask, freed, self, all⟩ :=
    prepare pre code member slot owner geom live ptr nz exclusive
  have saves := push_footprint c.call.args c.call.mem
  have headers := header_footprint (pushed c.call.args c.call.mem) s.ptr
  have base := saves.trans headers
  have transit := dropUser_transit pre.inv.1 slot rfl (show s.occ.isUser = true by rw [live]; rfl)
  rw [owner] at transit
  have d := mask_dispatch v _ inv member geom (pre.inj.of_space base.space) code transit
    (congrArg Prod.fst fv) mask freed self all
  obtain ⟨_,w,path,fw,next⟩ := d.resolve_right (fun h => h.1 fast)
  have frame := fw.trans fv
  have stores := KeptBytes.store (headerMem c.call s.ptr) (g.addr + 28) (g.freed ||| selfMask s.idx)
  have tail := headers.trans stores
  have inHeap {a} (h : a ∈ headerWrites s.ptr ++ [(g.addr+28,4)]) : MetaWrite c.H a := by
    rcases List.mem_append.mp h with hd | ht
    · exact header_metaWrite pre.inv.1 slot hd
    · obtain rfl := List.mem_singleton.mp ht; exact mask_metaWrite pre.inv.1 member
  have restored := (pushed_restorable pre).of_kept tail (pre.inj.of_space saves.space)
    (fun k hk a ha => meta_keeps_saved pre bound hk (inHeap ha))
  obtain ⟨o, finish, back, store, df⟩ := restored_return restored pre.ret
    (sp := congrArg (fun q => q.2.1) frame) (frame := congrArg (fun q => q.2.2.2.2) frame)
  refine ⟨o, start.exec (path.exec finish), ?_⟩
  have kb := saves.trans tail
  have footprint : KeptBytes c.call.mem o.store
      (saveWrites c.call.rsp ++ (headerWrites s.ptr ++ [(g.addr+28,4)])) := store ▸ kb
  have zones : ∀ a ∈ saveWrites c.call.rsp ++ (headerWrites s.ptr ++ [(g.addr+28,4)]),
      LocalWrite c mappedFreeScratch a := by
    intro a ha
    rcases List.mem_append.mp ha with hs | hm
    · exact .inl (mapped_save_inside pre hs)
    · exact .inr (.inr (inHeap hm))
  refine ⟨⟨pure_post pre bound footprint (fun a h => mapped_pure pre (zones a h)) back df (store ▸ next) rfl
    (H' := (dropUser c.H s.ptr).updMetas (orMeta g s.idx)) rfl rfl rfl ?_,mapped_bytes_of_kept pre footprint zones⟩,RetiredPages.ofKept footprint⟩
  rw [ptr]; exact allocs_dropUser

/-- On the mapped-object precondition, each pure branch returns with the
112-byte frame. A nonzero release length reaches the physical munmap prefix. -/
theorem mapped_free_cases_pages {Rule} {c : HeapCall} (pre : (mappedFreeSpec Rule).pre c c.call.args c.call.mem) :
    (∃ o, ExecWithin image 65271 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) o ∧
      (mappedFreePagesSpec Rule).post c o []) ∨
    ∃ g s mi H w m, g.maplen ≠ 0 ∧ s.ptr = word c.call.args 7 ∧ mi.2 ≠ 0 ∧
      StepsLe image 65265 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) (blk 33 Fn.__libc_free.b33 w m []) ∧
      Released c g s mi H w m := by
  obtain ⟨hp,allowed,_⟩ := pre
  by_cases nil : word c.call.args 7 = 0
  · obtain ⟨o,run,back,store,df⟩ := null_run c.call nil hp.ret
    exact .inl ⟨o,run.mono (by decide),⟨null_post hp nil back store df,fun _ _ _ _ => by rw [store]⟩,fun _ => .inl (by rw [store])⟩
  obtain ⟨g,member,s,slot,n,owner,geom,live,ptr,mapped⟩ := allowed.resolve_left nil
  have bound := boundaryApart hp
  have ex := headerExclusive hp.inv.1 slot live
  have nz : s.ptr ≠ 0 := ptr ▸ nil
  by_cases fast : fastCase g s.idx
  · obtain ⟨o,run,post⟩ := fast_mapped_run (Rule := Rule) hp hp.code bound member slot owner geom live ptr.symm nz ex fast
    exact .inl ⟨o,run.mono (by decide),post⟩
  obtain ⟨mi,H,w,m,run,ready⟩ := slow_run hp hp.code bound member slot owner geom live ptr.symm nz ex fast
  by_cases zero : mi.2 = 0
  · rw [ite_eq_left zero] at run
    obtain ⟨o,finish,back,store,df⟩ := restored_return ready.saved hp.ret ready.sp ready.regs
    obtain ⟨W,kb,small⟩ := ready.mappedFrame mapped
    refine .inl ⟨o,run.exec finish,⟨pure_post hp bound (W := W) (store ▸ kb) (fun a h => mapped_pure hp (small a h))
      back df (store ▸ ready.inv) ready.rel.keeps.regions (ntf_charges ready.rel).2
      (congrArg Ctx.initDone ready.rel.keeps.ctx) (by simp only [HeapState.dataPages,ready.rel.keeps.regions,(ntf_charges ready.rel).1]; rfl)
      ?_,mapped_bytes_of_kept hp (store ▸ kb) small⟩,RetiredPages.ofKept (store ▸ kb)⟩
    rw [ntf_allocs ready.rel,ptr]; exact allocs_dropUser
  · rw [ite_eq_right zero] at run
    exact .inr ⟨g,s,mi,H,w,m,mapped,ptr,zero,run,ready⟩

theorem mapped_free_cases {Rule} {c : HeapCall} (pre : (mappedFreeSpec Rule).pre c c.call.args c.call.mem) :
    (∃ o, ExecWithin image 65271 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) o ∧
      (mappedFreeSpec Rule).post c o []) ∨
    ∃ g s mi H w m, g.maplen ≠ 0 ∧ s.ptr = word c.call.args 7 ∧ mi.2 ≠ 0 ∧
      StepsLe image 65265 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) (blk 33 Fn.__libc_free.b33 w m []) ∧
      Released c g s mi H w m := by
  exact (mapped_free_cases_pages pre).imp_left fun ⟨o,run,post⟩ => ⟨o,run,post.1⟩

end ProvableZdr.Mallocng.Free
