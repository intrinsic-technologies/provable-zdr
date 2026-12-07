import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFileSpec

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call Range KeptBytes ExecWithin StepsLe SatisfiesWithin)
open ProvableZdr.Llama2c.Musl.Mman.Unmap

/-- All actual writes in a FILE release fit above the prompt at entry RSP - 1097. -/
private def NarrowFrame (c : HeapCall) (m : KernelData) : Prop :=
  ∃ W, KeptBytes c.call.mem m W ∧ ∀ w ∈ W, LocalWrite c 1096 w

private theorem narrow_stack {c : HeapCall} {v m k n}
    (hp : HeapPre c v m freeScratch none) (cap : k ≤ 1096) (width : n ≤ k) :
    Within (c.call.rsp - BitVec.ofNat 64 k, n) (scratchBase c 1096, 1096) := by
  have room := Nat.le_trans (by decide : 1096 ≤ freeScratch) hp.stack.1
  simp only [Within, scratchBase, ProvableZdr.Llama2c.rsp_sub_toNat room,
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans cap room)]
  omega

private theorem narrow_save {c : HeapCall} {v m w} (hp : HeapPre c v m freeScratch none)
    (hw : w ∈ saveWrites c.call.rsp) : LocalWrite c 1096 w := by
  simp only [saveWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;>
    exact .inl (narrow_stack hp (by decide) (by decide))

private theorem narrow_push {c : HeapCall} {m} (hp : HeapPre c c.call.args c.call.mem freeScratch none)
    (frame : NarrowFrame c m) (pc : BitVec 64) :
    NarrowFrame c (memStore m (childSP c.call) pc) := by
  obtain ⟨W, kb, small⟩ := frame
  refine ⟨_, kb.trans (KeptBytes.store m _ pc), ?_⟩
  intro w hw
  rcases List.mem_append.mp hw with prev | last
  · exact small w prev
  · obtain rfl := List.mem_singleton.mp last
    exact .inl (narrow_stack hp (by decide : 48 ≤ 1096) (by decide))

private theorem narrow_outside {c : HeapCall} {x : BitVec 64}
    (hp : HeapPre c c.call.args c.call.mem freeScratch none)
    (out : OutsideAll (ownWrites c fileFreeScratch) x.toNat ∨
      (x = c.call.rsp - 1097 ∧ OutsideAll [(ctxAddr, ctxSize), (errnoAddr c.tp, 4)] x.toNat)) :
    OutsideAll (ownWrites c 1096) x.toNat := by
  have room := Nat.le_trans (by decide : fileFreeScratch ≤ freeScratch) hp.stack.1
  have small := ProvableZdr.Llama2c.rsp_sub_toNat (a := c.call.rsp)
    (Nat.le_trans (by decide : 1096 ≤ fileFreeScratch) room)
  intro w hw
  simp only [ownWrites, scratch, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · rcases out with h | ⟨_, h⟩ <;> exact h _ (by simp [ownWrites])
  · rcases out with h | ⟨_, h⟩ <;> exact h _ (by simp [ownWrites, scratch])
  · intro hit
    change (c.call.rsp - BitVec.ofNat 64 1096).toNat ≤ x.toNat ∧
      x.toNat < (c.call.rsp - BitVec.ofNat 64 1096).toNat + 1096 at hit
    rw [small] at hit
    rcases out with h | ⟨rfl, _⟩
    · have fits := Nat.le_trans (by decide : 1096 ≤ fileFreeScratch) room
      apply h (scratchBase c fileFreeScratch, fileFreeScratch) (by simp [ownWrites, scratch])
      simp only [scratchBase, ProvableZdr.Llama2c.rsp_sub_toNat room]
      exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide : 1096 ≤ fileFreeScratch) _) hit.1,
        by simpa only [Nat.sub_add_cancel room, Nat.sub_add_cancel fits] using hit.2⟩
    · have addr := ProvableZdr.Llama2c.rsp_sub_toNat (a := c.call.rsp)
        (Nat.le_trans (by decide : 1097 ≤ fileFreeScratch) room)
      change (c.call.rsp - 1097).toNat = _ at addr
      rw [addr] at hit
      change 1488 ≤ c.call.rsp.toNat at room
      omega

private theorem narrow_pure {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {w}
    (write : LocalWrite c 1096 w) : PureWrite c w := by
  rcases write with inside | other
  · exact .inl (inside.trans (stack_within pre (k := 1096) (n := 1096)
      (by decide) (Nat.le_refl _)))
  · exact .inr other

private theorem narrow_bytes {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {m W}
    (kb : KeptBytes c.call.mem m W) (small : ∀ w ∈ W, LocalWrite c 1096 w) :
    FileFreeBytes c m := by
  intro x low off out
  apply (HeapFrameW.of_kept (H := c.H) (H' := c.H) (W := ownWrites c 1096)
    kb pre.inj pre.sys.files (pre.sys.space.imp fun _ h => h.1)
    (fun w hw => pure_writable pre (narrow_pure pre (small w hw))) ?_).bytes x low off (narrow_outside pre out)
  intro w hw
  rcases small w hw with stack | ctx | field
  · exact .inl ⟨_, by simp [ownWrites, scratch], stack⟩
  · exact .inl ⟨_, List.mem_cons_self, ctx⟩
  · obtain ⟨q, hq, _, fits⟩ := field.region
    exact .inr ⟨q, List.mem_append_left _ hq, fits⟩

private noncomputable def fileNtfSpec : FnSpec KernelData :=
  { ntfDF with post := fun c o => ntfDF.post c o ∧ KeptBytes c.call.mem o.store (fileNtfWrites c) }

private theorem fileNtfWithin (frame : FileNtfFrame) :
    SatisfiesWithin image "nontrivial_free" fileNtfSpec (fun c => Ntf.ntfBound (64 - c.g.sc)) := by
  intro c args m pre
  obtain ⟨rfl, rfl⟩ := pre.holds
  obtain ⟨t, o, ent, run, post⟩ := ntfDF_within c c.call.args c.call.mem pre
  exact ⟨t, o, ent, run, post, frame c pre ent run⟩

private def recursiveWrites (c : Call) (g : Meta) (H : HeapState) : List Range :=
  (childSP c, 8) :: (childSP c - BitVec.ofNat 64 (ntfWriteDepth g), ntfWriteDepth g + 8) :: H.footprint

private theorem fileReleaseCall (ntf : FileNtfFrame) {c : HeapCall} {m H W g s} (v : Regs)
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (code : c.E.code = image.code)
    (inv : HeapInv c.E m H) (kb : KeptBytes c.call.mem m W) (regions : H.regions = c.H.regions)
    (member : g ∈ H.metas) (geom : SlotGeom g s) (transit : ∀ x ∈ H.slots, x.owner = g.addr → x.idx ≠ s.idx)
    (frame : MaskFrame v = readyFrame c.call g s) :
    ∃ w m' H' mi, StepsLe image (20 + Ntf.ntfBound (64-g.sc)) (blk 29 Fn.__libc_free.b29 v m [])
        (blk 31 Fn.__libc_free.b31 w m' []) ∧
      NtfRel H g s.idx H' mi ∧ HeapInv c.E m' H' ∧ KeptBytes m m' (calleeWrites c.call g H) ∧
      KeptBytes m m' (recursiveWrites c.call g H) ∧ word w 0 = mi.1 ∧ word w 2 = mi.2 ∧ word w 4 = c.call.rsp - 40 ∧
      word w 12 = mallocLockAddr ∧ ReturnRegs w = ReturnRegs c.call.args := by
  have locks := needLocks_zero inv
  obtain ⟨a, step, lock, three, five, four, fa⟩ := b29_unlocked v m [] locks.1 locks.2
  have sp : word a 4 = c.call.rsp - 40 := (congrArg (Value.get 64) four).trans (congrArg (fun q => q.2.1) frame)
  have pushAt : word a 4 - 8 = childSP c.call := by rw [sp,childSP]; bv_omega
  have sub := stack_within pre (k := 48) (n := 8) (by decide) (by decide)
  have wr : Writable image.code m (word a 4 - 8) 8 := by
    rw [pushAt,← code]; exact kb.writable (pre.stack.2.2.sub sub.1 sub.2)
  obtain ⟨u, call, addr, index, lock', usp, fu⟩ := b30_call a m [] wr
  rw [pushAt] at call usp
  have push := KeptBytes.store m (childSP c.call) releasePC
  have after := child_push_inv pre inv (pre.inj.of_space kb.space) regions releasePC
  let d : NtfCtx := ⟨⟨u,memStore m (childSP c.call) releasePC⟩,c.E,H,g,s.idx⟩
  have idx : word a 5 = BitVec.ofNat 64 s.idx := (congrArg (Value.get 64) five).trans (congrArg (fun q => q.2.2.1) frame)
  have ret : d.call.ret = releasePC := by
    change memLoad _ (word u 4) 64 = _; rw [usp]; exact child_push_return pre kb releasePC
  have hp : ntfDF.pre d u d.call.mem := ntf_ready u pre code regions after (kb.trans push) member usp
    (addr.trans ((congrArg (Value.get 64) three).trans (congrArg Prod.fst frame)))
    (by rw [index,idx]; simp) geom.idxLe geom.availClear geom.freedClear transit
    (by rw [child_push_return pre kb]; decide +kernel)
  obtain ⟨o,⟨⟨⟨back,H',mi,rel,hmem,val,len,writes⟩,df⟩,tight⟩,resume⟩ := StepsLe.call (fileNtfWithin ntf) func_free call hp
  have accept : Frame.accepts (some ⟨64,releasePC⟩) o.tag = true := by rw [back.1,ret]; rfl
  have path := resume _ accept (by rw [Thread.enter_of_func func_free]; rfl)
  have ss : d.stack = childStack c.call g := by unfold NtfCtx.stack; change (word u 4 - _,_) = _; rw [usp]; rfl
  have footprint : KeptBytes d.call.mem o.store (d.stack :: H.footprint) := writes
  rw [ss] at footprint
  have k := push.trans footprint
  have h := ntf_charges rel
  have inv' : HeapInv c.E o.store H' := ⟨rel.wf inv.1 member geom.idxLe geom.availClear geom.freedClear transit,
    hmem,(inv.2.2.of_kept k).congr rel.keeps.regions h.2 (congrArg Ctx.brk rel.keeps.ctx) h.1⟩
  refine ⟨o.values,o.store,H',mi,((StepsLe.blockAt func_free step (n := 4) (by decide)).trans path).mono ?_,
    rel, inv', k, ?_, val,len,?_,?_,?_⟩
  · change 4 + (max 1 ((Fn.__libc_free.ir place___libc_free).counts 30).length + (Ntf.ntfBound (64-g.sc)+1)) ≤ _
    have count : max 1 ((Fn.__libc_free.ir place___libc_free).counts 30).length ≤ 8 := by decide
    omega
  · change KeptBytes d.call.mem o.store ((word u 4 - BitVec.ofNat 64 (ntfWriteDepth g), _) :: H.footprint) at tight
    rw [usp] at tight
    exact push.trans tight
  · rw [back.2.1]; change word u 4 + 8 = _; rw [usp,childSP]; bv_omega
  · exact back.2.2.2.2.1.trans ((congrArg (Value.get 64) lock').trans lock)
  · exact (returnRegs_of_saved back.2.2 df).trans (fu.trans (fa.trans (congrArg (fun q => q.2.2.2.2) frame)))

private theorem fileSlowRun (ntf : FileNtfFrame) {c : HeapCall} {g s} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (bound : BoundaryApart c) (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots)
    (owner : s.owner = g.addr) (geom : SlotGeom g s) (live : s.occ = .user 1264)
    (ptr : word c.call.args 7 = s.ptr) (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr) (slow : ¬ fastCase g s.idx) :
    ∃ mi H w m, StepsLe image 65265 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem [])
        (if mi.2 = 0 then blk 21 Fn.__libc_free.b21 w m [] else blk 33 Fn.__libc_free.b33 w m []) ∧
      Released c g s mi H w m ∧ NarrowFrame c m := by
  obtain ⟨v, start, inv, frame⟩ := slow_prepare pre code member slot owner geom live ptr nz exclusive slow
  have transit := dropUser_transit pre.inv.1 slot rfl (show s.occ.isUser = true by rw [live]; rfl)
  rw [owner] at transit
  have saves := push_footprint c.call.args c.call.mem
  have headers := header_footprint (pushed c.call.args c.call.mem) s.ptr
  have base := saves.trans headers
  obtain ⟨u,m,H,mi,call,rel,inv',writes,tight,val,len,sp,lock,kept⟩ := fileReleaseCall ntf v pre code inv base
    rfl member geom transit frame
  obtain ⟨w,unlock,after,three,five,endSp,regs⟩ := unlock_run u m pre code (base.trans writes)
    inv' rel.keeps.regions sp lock
  rw [len] at unlock
  let finalMem := unlockedMem c.call m
  let W := headerWrites s.ptr ++ (calleeWrites c.call g (dropUser c.H s.ptr) ++ [(childSP c.call,8)])
  have deep : ∀ a ∈ W, DeepWrite c g a := by
    intro a ha
    rcases List.mem_append.mp ha with hd | callee
    · exact .inr (.inr (header_metaWrite pre.inv.1 slot hd))
    rcases List.mem_append.mp callee with rec | last
    · change a ∈ (childSP c.call,8) :: childStack c.call g :: c.H.footprint at rec
      rcases List.mem_cons.mp rec with rfl | rec
      · exact push_deep pre g
      rcases List.mem_cons.mp rec with rfl | foot
      · exact .inl ⟨Nat.le_refl _,Nat.le_refl _⟩
      · exact foot_deep pre.inv.1 foot
    · obtain rfl := List.mem_singleton.mp last; exact push_deep pre g
  have changes : KeptBytes (pushed c.call.args c.call.mem) finalMem W :=
    headers.trans (writes.trans (KeptBytes.store m (childSP c.call) unlockPC))
  have stack := (pushed_restorable pre).of_kept changes (pre.inj.of_space saves.space)
    (fun k hk a ha => deep_saved pre bound hk (deep a ha))
  refine ⟨mi,H,w,finalMem,(start.trans (call.trans unlock)).mono ?_,
    ⟨rel,after,⟨_,saves.trans changes,?_⟩,stack,five.trans val,three.trans len,endSp,regs.trans kept,?_⟩, ?_⟩
  · unfold Ntf.ntfBound; omega
  · intro a ha; rcases List.mem_append.mp ha with hd | tail
    · exact .inl (save_inside pre hd)
    · exact deep_pure pre (deep a tail)
  · intro mapped
    refine ⟨_,saves.trans changes,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with saved | other
    · exact .inl (mapped_save_inside pre saved)
    · exact mapped_deep_write pre mapped (deep a other)
  · have pushSlot : LocalWrite c 1096 (childSP c.call, 8) :=
      .inl (narrow_stack pre (by decide : 48 ≤ 1096) (by decide))
    have cap := file_prompt_below_writes geom live
    have window := narrow_stack pre (k := 48 + ntfWriteDepth g) (n := ntfWriteDepth g + 8)
      (by omega) (by omega)
    have child : Within (childSP c.call - BitVec.ofNat 64 (ntfWriteDepth g), ntfWriteDepth g + 8)
        (scratchBase c 1096, 1096) := by
      simpa only [childSP, BitVec.sub_sub, BitVec.ofNat_add, show BitVec.ofNat 64 48 = (48 : BitVec 64) from rfl] using window
    refine ⟨_, saves.trans (headers.trans (tight.trans (KeptBytes.store m (childSP c.call) unlockPC))), ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with save | ha
    · exact narrow_save pre save
    rcases List.mem_append.mp ha with header | ha
    · exact .inr (.inr (header_metaWrite pre.inv.1 slot header))
    rcases List.mem_append.mp ha with recursion | final
    · change a ∈ (childSP c.call, 8) :: (_, _) :: c.H.footprint at recursion
      rcases List.mem_cons.mp recursion with rfl | recursion
      · exact pushSlot
      rcases List.mem_cons.mp recursion with rfl | foot
      · exact .inl child
      · unfold HeapState.footprint at foot
        simp only [List.mem_cons, List.mem_append, List.mem_map] at foot
        rcases foot with (rfl | ⟨a, haddr, rfl⟩) | ⟨y, hy, rfl⟩
        · exact .inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
        · exact .inr (.inr (struct_metaWrite pre.inv.1 (List.mem_append.mpr haddr)))
        · exact .inr (.inr (group_metaWrite pre.inv.1 hy))
    · obtain rfl := List.mem_singleton.mp final
      exact pushSlot

private theorem fast_file_run {Rule} {c : HeapCall} {g s n}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (bound : BoundaryApart c)
    (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots) (owner : s.owner = g.addr)
    (geom : SlotGeom g s) (live : s.occ = .user n) (ptr : word c.call.args 7 = s.ptr)
    (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr) (fast : fastCase g s.idx) :
    ∃ o, ExecWithin image 231 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) o ∧
      (fileFreePagesSpec Rule).post c o [] := by
  obtain ⟨v, start, inv, fv, mask, freed, self, all⟩ :=
    prepare pre code member slot owner geom live ptr nz exclusive
  have saves := push_footprint c.call.args c.call.mem
  have headers := header_footprint (pushed c.call.args c.call.mem) s.ptr
  have base := saves.trans headers
  have transit := dropUser_transit pre.inv.1 slot rfl (show s.occ.isUser = true by rw [live]; rfl)
  rw [owner] at transit
  have d := mask_dispatch v _ inv member geom (pre.inj.of_space base.space) code transit
    (congrArg Prod.fst fv) mask freed self all
  obtain ⟨_, w, path, fw, next⟩ := d.resolve_right (fun h => h.1 fast)
  have frame := fw.trans fv
  have stores := KeptBytes.store (headerMem c.call s.ptr) (g.addr + 28) (g.freed ||| selfMask s.idx)
  have tail := headers.trans stores
  have inHeap {a} (h : a ∈ headerWrites s.ptr ++ [(g.addr + 28, 4)]) : MetaWrite c.H a := by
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
      (saveWrites c.call.rsp ++ (headerWrites s.ptr ++ [(g.addr + 28, 4)])) := store ▸ kb
  have zones : ∀ a ∈ saveWrites c.call.rsp ++ (headerWrites s.ptr ++ [(g.addr + 28, 4)]),
      LocalWrite c 1096 a := by
    intro a ha
    rcases List.mem_append.mp ha with hs | hm
    · exact narrow_save pre hs
    · exact .inr (.inr (inHeap hm))
  refine ⟨pure_post pre bound footprint (fun a h => narrow_pure pre (zones a h)) back df (store ▸ next) rfl
    (H' := (dropUser c.H s.ptr).updMetas (orMeta g s.idx)) rfl rfl rfl ?_,
    narrow_bytes pre footprint zones, RetiredPages.ofKept footprint⟩
  rw [ptr]; exact allocs_dropUser

private theorem file_free_cases_pages (ntf : FileNtfFrame) {Rule} {c : HeapCall}
    (pre : (fileFreePagesSpec Rule).pre c c.call.args c.call.mem) :
    (∃ o, ExecWithin image 65271 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) o ∧
      (fileFreePagesSpec Rule).post c o []) ∨
    ∃ g s mi H w m, NarrowFrame c m ∧ s.ptr = word c.call.args 7 ∧ mi.2 ≠ 0 ∧
      StepsLe image 65265 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem [])
        (blk 33 Fn.__libc_free.b33 w m []) ∧
      Released c g s mi H w m := by
  obtain ⟨hp, allowed, _⟩ := pre
  by_cases nil : word c.call.args 7 = 0
  · obtain ⟨o, run, back, store, df⟩ := null_run c.call nil hp.ret
    exact .inl ⟨o, run.mono (by decide), null_post hp nil back store df,
      fun _ _ _ _ => by rw [store], fun _ => .inl (by rw [store])⟩
  have alloc := allowed.resolve_left nil
  obtain ⟨s, slot, site⟩ := List.mem_filterMap.mp alloc
  cases live : s.occ with
  | group _ => simp [live] at site
  | user size =>
    simp only [live, Option.some.injEq, Prod.mk.injEq] at site
    obtain ⟨ptr, hsize⟩ := site
    subst hsize
    obtain ⟨g, member, owner, geom⟩ := hp.inv.1.slotOk s slot
    have bound := boundaryApart hp
    have ex := headerExclusive hp.inv.1 slot live
    have nz : s.ptr ≠ 0 := ptr ▸ nil
    by_cases fast : fastCase g s.idx
    · obtain ⟨o, run, post⟩ := fast_file_run (Rule := Rule) hp hp.code bound member slot owner.symm
        geom live ptr.symm nz ex fast
      exact .inl ⟨o, run.mono (by decide), post⟩
    obtain ⟨mi, H, w, m, run, ready, narrow⟩ := fileSlowRun ntf hp hp.code bound member slot owner.symm
      geom live ptr.symm nz ex fast
    by_cases zero : mi.2 = 0
    · rw [ite_eq_left zero] at run
      obtain ⟨o, finish, back, store, df⟩ := restored_return ready.saved hp.ret ready.sp ready.regs
      obtain ⟨W, kb, small⟩ := narrow
      refine .inl ⟨o, run.exec finish,
        pure_post hp bound (W := W) (store ▸ kb) (fun a h => narrow_pure hp (small a h))
          back df (store ▸ ready.inv) ready.rel.keeps.regions (ntf_charges ready.rel).2
          (congrArg Ctx.initDone ready.rel.keeps.ctx)
          (by simp only [HeapState.dataPages, ready.rel.keeps.regions, (ntf_charges ready.rel).1]; rfl)
          ?_,
        narrow_bytes hp (store ▸ kb) small, RetiredPages.ofKept (store ▸ kb)⟩
      rw [ntf_allocs ready.rel, ptr]; exact allocs_dropUser
    · rw [ite_eq_right zero] at run
      exact .inr ⟨g, s, mi, H, w, m, narrow, ptr, zero, run, ready⟩

private theorem fileUnmapSite {c : HeapCall} {g s mi H v m} (outer : HeapPre c c.call.args c.call.mem freeScratch none)
    (ready : Released c g s mi H v m) (nz : mi.2 ≠ 0) (ax : word v 0 = errnoAddr c.tp)
    (narrow : NarrowFrame c m) (stack : List (Frame KernelData)) :
    ∃ d r, (blk 34 Fn.__libc_free.b34 v m stack).blockStep image =
      .ofOption (Thread.enterFn image "__munmap" d.args d.mem (.call "__libc_free" 35 (some ⟨64,unmapPC⟩) :: stack)) ∧
      NarrowFrame c d.mem ∧ UnmapSite c g s mi H v d r := by
  obtain ⟨W,kb,pure⟩ := ready.frame
  have atPush : word v 4 - 8 = childSP c.call := by rw [ready.sp,childSP]; bv_omega
  have read := (released_errno outer ready).2.2.1
  obtain ⟨u,call,p,n,err,_,sp,frame⟩ := b34_call v m stack (ax ▸ read) (atPush ▸ (release_push_room outer kb).2)
  rw [atPush] at call sp
  have regs := frame.trans ready.regs
  have fs := (congrArg (fun q => q.2.2.1.1) regs).trans outer.fs
  have args : munmapArgs u = ⟨mi.1,mi.2⟩ := by unfold munmapArgs; rw [p,n,ready.ptr,ready.len]
  have pushed := released_push outer ready unmapPC
  have ret := child_push_return outer kb unmapPC
  obtain ⟨r,member,target,_,erased,_⟩ := release_region ready.rel (outer.inv.1.dropUser _) ready.inv.1 nz
  exact ⟨⟨u,_⟩,r,call,narrow_push outer narrow unmapPC,pushed,member,target,erased,args,wrapper_pre outer pushed member target sp fs args ret,
    sp,err.trans ax,(show memLoad (memStore m (childSP c.call) unmapPC) (word u 4) 64 = unmapPC by rw [sp]; exact ret),regs⟩

private theorem file_wrapper_bytes {c g s mi H v d r value o} (site : UnmapSite c g s mi H v d r)
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (narrow : NarrowFrame c d.mem)
    (out : UnmapResult d r o value) : FileFreeBytes c o.store := by
  obtain ⟨W, kb, small⟩ := narrow
  have before := narrow_bytes hp kb small
  have member : r ∈ c.H.regions := site.ready.rel.keeps.regions ▸ site.member
  have room112 : 112 ≤ c.call.rsp.toNat :=
    Nat.le_trans (by decide : 112 ≤ freeScratch) hp.stack.1
  have room1096 : 1096 ≤ c.call.rsp.toNat :=
    Nat.le_trans (by decide : 1096 ≤ freeScratch) hp.stack.1
  have a112 := ProvableZdr.Llama2c.rsp_sub_toNat room112
  have a1096 := ProvableZdr.Llama2c.rsp_sub_toNat room1096
  intro x low off outside
  apply Eq.trans _ (before x low off outside)
  have tight := narrow_outside hp outside
  apply out.cm.bytes x low
  · intro changed
    exact off r (List.mem_append_left _ member) changed.2
  · intro w hw
    rw [site_writes site hp] at hw
    rcases List.mem_cons.mp hw with rfl | tail
    · have bound := tight (scratchBase c 1096, 1096) (by simp [ownWrites, scratch])
      intro hit
      apply bound
      change (scratchBase c 1096).toNat ≤ x.toNat ∧
        x.toNat < (scratchBase c 1096).toNat + 1096
      change (c.call.rsp - BitVec.ofNat 64 112).toNat ≤ x.toNat ∧
        x.toNat < (c.call.rsp - BitVec.ofNat 64 112).toNat + 64 at hit
      simp only [scratchBase, a1096]
      rw [a112] at hit
      omega
    · obtain rfl := List.mem_singleton.mp tail
      exact tight _ (by simp [ownWrites, scratch])

private theorem file_return_pages {Rule c g s mi H v d r o rs} (site : UnmapSite c g s mi H v d r)
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (narrow : NarrowFrame c d.mem)
    (ptr : s.ptr = word c.call.args 7) (rule : HeapRuleAt c.call.mem.current Rule)
    (post : munmapDFSpec.post d o rs) :
    o.tag = some ⟨64, unmapPC⟩ ∧
      ∃ final, ExecWithin image 10 (blk 35 Fn.__libc_free.b35 o.values o.store []) final ∧
        (fileFreePagesSpec Rule).post c final rs := by
  obtain ⟨real, df⟩ := post
  obtain ⟨W, kb, _⟩ := site.ready.frame
  have sys := hp.sys.of_kept kb
  obtain ⟨value, eff, mappings⟩ := wrapper_effect_pages site.target site.args site.pre sys (hp.inj.of_space kb.space) real
  obtain ⟨J, after⟩ := after_release site.ready.inv.1 site.member site.erased value
  have slot := site_slot site hp
  have keep := eff.ret.2.2
  have err : word o.values 12 = Musl.errnoSlotOf d.args d.mem := (keep.2.2.1.trans site.errno).trans slot.symm
  have wr := (returned_words site hp eff).1.2.2.2
  rw [hp.code, ← slot] at wr
  obtain ⟨w, restore, wsp, wregs⟩ := b35_restore o.values o.store [] (err ▸ wr)
  rw [err] at restore
  have actual := restored_effect eff ((word o.values 13).setWidth 32) wr
  have regs : ReturnRegs o.values = ReturnRegs c.call.args := by
    apply Eq.trans _ site.regs
    exact Prod.ext keep.2.2.2.2.1 (Prod.ext keep.2.2.2.2.2.1 (Prod.ext keep.2.2.2.2.2.2 df))
  have sp : word w 4 = c.call.rsp - 40 := by
    change w[4].get 64 = _; rw [wsp]; change word o.values 4 = _; rw [eff.ret.2.1]
    change word d.args 4 + 8 = _; rw [site.sp]; unfold childSP; bv_omega
  obtain ⟨final, epilogue, back, last, flag⟩ := restored_return (returned_words site hp actual).2 hp.ret sp (wregs.trans regs)
  obtain ⟨_, hb⟩ := kb.eq
  have cur : d.mem.current = c.call.mem.current := by rw [hb]
  have trace := munmap_trace (cur ▸ rule) real
  refine ⟨eff.ret.1.trans (congrArg (fun x => some (⟨64, x⟩ : Value)) site.ret), final,
    (ExecWithin.next func_free restore epilogue).mono
      (by change max 1 ((Fn.__libc_free.ir place___libc_free).counts 35).length + 6 ≤ 10; decide), ?_⟩
  refine ⟨mapped_post site hp ptr (cur ▸ trace) actual after back last flag,
    last ▸ file_wrapper_bytes site hp narrow actual, ?_⟩
  intro x
  rw [last]
  have space := (ProvableZdr.Llama2c.KeptBytes.store o.store (Musl.errnoSlotOf d.args d.mem) ((word o.values 13).setWidth 32)).space
  rw [space, ← kb.space]
  exact mappings x

private theorem file_segment_pages {c g s mi H v m Rule}
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (narrow : NarrowFrame c m)
    (ptr : s.ptr = word c.call.args 7) (rule : HeapRuleAt c.call.mem.current Rule)
    (ready : Released c g s mi H v m) (nz : mi.2 ≠ 0) (ax : word v 0 = errnoAddr c.tp)
    {K : Knows} {L : Lifting image K} {tid : Tid} (entry : CallsTaskEntry c.call.mem tid)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData)) :
    CallsSegment L tid obs (CallsEnd image (fileFreePagesSpec Rule) c stack tid obs acc) mappedBudget acc
      (blk 34 Fn.__libc_free.b34 v m stack) := by
  obtain ⟨d, r, call, narrowD, site⟩ := fileUnmapSite hp ready nz ax narrow stack
  have entered : Thread.enterFn image "__munmap" d.args d.mem (.call "__libc_free" 35 (some ⟨64, unmapPC⟩) :: stack) =
      some (uBlock 0 Fn.__munmap.b0 d.args d.mem (.call "__libc_free" 35 (some ⟨64, unmapPC⟩) :: stack)) := by
    rw [Thread.enterFn_of_func func___munmap]; rfl
  obtain ⟨n, u, path, bound, last, fn, frames, _⟩ := steps_to_last (t := blk 34 Fn.__libc_free.b34 v m stack)
    func_free (by rw [call, entered]; simp)
  have loc : ExpiryLocalImage image → ExpiryLocal image.code (blk 34 Fn.__libc_free.b34 v m stack).cursor.body :=
    fun yes => yes "__libc_free" _ 34 _ func_free rfl
  have small : n ≤ 10 := Nat.le_trans (Nat.le_of_lt bound)
    (by change max 1 ((Fn.__libc_free.ir place___libc_free).counts 34).length ≤ 10; decide)
  refine (CallsInvariant.steps (b := 1 + callsBudget image "__munmap" munmapDFSpec 0 + 1 + 10) loc path ?_).mono
    (Nat.add_le_add_right small _)
  obtain ⟨W, kb, _⟩ := site.ready.frame
  obtain ⟨_, be⟩ := kb.eq
  have task : CallsTaskEntry d.mem tid := entry.of_tasks (by rw [be]) (by rw [be])
  apply SatisfiesCalls.call_cont munmap_df_satisfies (c := d) (Nat.zero_le _) site.pre task.current task.alone
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (by rw [last, call, fn, frames])
  · intro o rs post
    obtain ⟨tag, final, ex, good⟩ := file_return_pages site hp narrowD ptr rule post
    rw [fn, frames]
    refine ⟨_, ret_call_next image "__libc_free" 35 _ stack o _ (Fn.__libc_free.b35 place___libc_free)
      (by rw [tag]; simp [Frame.accepts]) func_free rfl, ?_⟩
    exact ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := fileFreePagesSpec Rule) (acc := acc) (rs := rs)
      ex rfl (fun hi => hi "__libc_free" _ 35 _ func_free rfl) good (fileFreePages_expiry Rule c rs)
  · intro _ _ _ h; exact h.elim

/-- Bounded FILE free including prompt preservation and retired pages. -/
theorem filePageBudget_of_frame (Rule : KernelState × Decision → Prop) (ntf : FileNtfFrame) :
    FilePageBudget Rule := by
  intro limit
  intro c args m _ pre stack
  obtain ⟨rfl, rfl⟩ := pre.1.holds
  have ent := enter0 c.call.args c.call.mem stack
  refine ⟨_, ent, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid entry α obs acc
  rcases file_free_cases_pages ntf pre with ⟨o, run, post⟩ | ⟨g, s, mi, H, v, z, cap, ptr, nz, path, ready⟩
  · have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := fileFreePagesSpec Rule) (rs := []) (s := stack)
      (acc := acc) (L := L) (tid := tid) (obs := obs) run rfl
      (fun hi => hi.enterFn (enter0 c.call.args c.call.mem [])) post (fileFreePages_expiry Rule c [])
    simp only [callsObserved, List.flatMap_nil, List.append_nil] at seg
    exact seg.mono (by omega)
  · obtain ⟨w, errno, site, ax⟩ := errno_call pre.1 ready
    obtain ⟨n, small, steps⟩ := path.trans errno
    have under : StepsN image n (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem stack)
        (blk 34 Fn.__libc_free.b34 w _ stack) := steps.append stack
    exact (CallsInvariant.steps (fun loc => loc.enterFn ent) under
      (file_segment_pages pre.1 (narrow_push pre.1 cap errnoPC) ptr pre.2.2 site nz ax entry obs acc stack)).mono
      (Nat.add_le_add_right small _)

end ProvableZdr.Mallocng.Free
