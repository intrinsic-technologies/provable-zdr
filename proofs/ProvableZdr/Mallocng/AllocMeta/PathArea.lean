import ProvableZdr.Mallocng.AllocMeta.Paths
import ProvableZdr.Mallocng.AllocMeta.AreaMem

/-!
# `alloc_meta`'s new area: the tail run (block 31 to the return)

Every new-area path (iv)–(vi) reaches block 31 with the area's page `p` taken and writable, the
heap's regions replaced by `regs` (the area's page a `metaArea` region) and the break `b'`
(`AtTail`). Blocks 31, 32 or 44, 33 and 15 then store the reserve, link the area, set its `check`
and issue its first slot; block 5 returns it (`area_tail`). The heap after is
`issueAvail (linkArea H₁ p regs cnt (p + 4096) b')`.
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs AllInjective NumDisjoint ExecWithin ExecWithin.step KeptBytes
  load_store_apart)

/-- The heap after a new area. -/
abbrev newHeap (H₁ : HeapState) (p : BitVec 64) (regs : List Region) (cnt : Nat) (b' : BitVec 64) :
    HeapState :=
  issueAvail (linkArea H₁ p regs cnt (p + 4096) b')

/-- Compare the old protected ranges with a region in the new layout. The new
region can be a reserve or a freshly linked metadata page. -/
theorem apartRegion {E H J w} (old : HeapWF E H) (new : HeapLayout E J)
    (hw : AmRange H w) {target : Region} (region : target ∈ J.regions)
    (groups : ∀ r ∈ H.regions, (∃ o,r.kind = .group o) → r ∈ J.regions)
    (areas : ∀ A ∈ H.areas, A ∈ J.areas)
    (otherGroup : ∀ o, target.kind ≠ .group o)
    (otherArea : target.kind = .metaArea → target.base ∉ H.areas) : NumDisjoint w target.range := by
  cases hw with
  | group hr eq part =>
    exact NumDisjoint.within part ⟨Nat.le_refl _,Nat.le_refl _⟩ (new.regions_disjoint
      (groups _ hr ⟨_,eq⟩) region (by rintro rfl; exact otherGroup _ eq))
  | held issued _ part =>
    obtain ⟨A,member,k,hk,addr,_⟩ := issued
    obtain ⟨prov,inside⟩ := new.areaRegion A (areas A member)
    have ne : (⟨A,4096,prov,.metaArea⟩ : Region) ≠ target := by
      rintro rfl
      exact otherArea rfl member
    apply NumDisjoint.within _ ⟨Nat.le_refl _,Nat.le_refl _⟩ (new.regions_disjoint inside region ne)
    change Within w (A,4096)
    obtain ⟨lo,hi⟩ := part
    dsimp only at lo hi
    have off := metaSlot_toNat (old.areaAligned A member) hk
    rw [show _ = metaSlot A k from addr,off] at lo hi
    change k < 101 at hk
    unfold metaBytes areaHeader at *
    constructor <;> dsimp only <;> omega

/-- **The state at block 31** of a new-area path. -/
structure AtTail (c : HeapCall) (H₁ : HeapState) (p : BitVec 64) (regs : List Region) (cnt : Nat)
    (b' : BitVec 64) (v : Regs) (z : KernelData) : Prop where
  frame : AmFrame c.call v z
  r5 : word v 5 = p
  r12 : word v 12 = BitVec.ofNat 64 cnt
  /-- The heap with the new regions and break, in memory. -/
  mem : HeapMem c.E z { H₁ with regions := regs, ctx := { H₁.ctx with brk := b' } }
  inj : AllInjective z
  layout : HeapLayout c.E H₁
  /-- The linked heap (before the first slot's issue) is well formed. -/
  wf : HeapWF c.E (linkArea H₁ p regs cnt (p + 4096) b')
  data : HeapData c.E z (newHeap H₁ p regs cnt b')
  sys : HeapSys z
  errno : ErrnoOk c.E z c.tp
  /-- The frame of the calls so far. -/
  sofar : HeapFrameW c.H (amWrites c) c.call.mem z (newHeap H₁ p regs cnt b')
  /-- The area's page. -/
  areaRW : Readable z p 4096 ∧ Writable c.E.code z p 4096
  areaReg : ∃ prov, (⟨p, 4096, prov, .metaArea⟩ : Region) ∈ regs
  pctx : NumDisjoint (p, 4096) (ctxAddr, ctxSize)
  page : ∀ f ∈ H₁.fieldsWithout [], NumDisjoint f.range (p, 4096)
  pwin : NumDisjoint (p, 4096) (amScratchBase c, amDepth + 8)
  ptp : NumDisjoint (c.tp, 8) (p, 4096)
  /-- The old tail area's `next` word. -/
  tailNext : H₁.tail ≠ 0 → Writable c.E.code z (H₁.tail + 8) 8 ∧
    (∀ f ∈ H₁.fieldsWithout [], NumDisjoint f.range (H₁.tail + 8, 8)) ∧
    NumDisjoint (H₁.tail + 8, 8) (p, 4096) ∧ NumDisjoint (H₁.tail + 8, 8) (ctxAddr, ctxSize) ∧
    NumDisjoint (H₁.tail + 8, 8) (amScratchBase c, amDepth + 8) ∧ NumDisjoint (c.tp, 8) (H₁.tail + 8, 8) ∧
    ∃ r ∈ c.H.regions, Within (H₁.tail + 8, 8) r.range
  /-- The relation to the entry's heap. -/
  init : H₁.ctx.initDone = 1
  metas : H₁.metas = c.H.metas
  slots : H₁.slots = c.H.slots
  rings : H₁.rings = c.H.rings
  frees : H₁.frees = c.H.frees
  base : H₁.dataBase = c.H.dataBase
  groupsOut : ∀ g ∈ regs, (∃ o, g.kind = .group o) → g ∈ c.H.regions
  groupsIn : ∀ g ∈ c.H.regions, (∃ o, g.kind = .group o) → g ∈ regs
  pages : (newHeap H₁ p regs cnt b').dataPages ≤ c.H.dataPages + 2
  areas : H₁.areas = c.H.areas
  bytes : AmBytes c.H c.call.mem z
  placement : AmPlacement c.H c.call.mem regs
  coverage : RegionCoverage c.H.regions regs

theorem AtTail.separatePage {c H p regs cnt b v z} (h : AtTail c H p regs cnt b v z)
    (pre : AmPre c c.call.args c.call.mem) {w} (hw : AmRange c.H w) : NumDisjoint w (p,4096) := by
  obtain ⟨prov,hr⟩ := h.areaReg
  have nd : (H.areas ++ [p]).Nodup := h.wf.areasNodup
  have fresh : p ∉ c.H.areas := fun hp =>
    (List.nodup_append.mp nd).2.2 _ (h.areas ▸ hp) _ List.mem_cons_self rfl
  exact apartRegion pre.inv.1 h.wf.layout hw (target := ⟨p,4096,prov,.metaArea⟩) hr h.groupsIn
    (fun A ha => List.mem_append_left _ (h.areas ▸ ha)) (fun _ e => by cases e) (fun _ => fresh)

theorem AtTail.separateNext {c H p regs cnt b v z} (h : AtTail c H p regs cnt b v z)
    (pre : AmPre c c.call.args c.call.mem) (nz : H.tail ≠ 0) {w} (hw : AmRange c.H w) :
    NumDisjoint w (H.tail+8,8) := by
  have member := tail_mem (H := H) (fun eq => nz (by simp only [HeapState.tail,eq]; rfl))
  have away := hw.apartHeader pre.inv.1 (h.areas ▸ member)
  obtain ⟨prov,hr⟩ := h.layout.areaRegion _ member
  have low := h.layout.regionsLow _ hr
  change H.tail.toNat + 4096 ≤ Memory.userLimit at low
  have off : (H.tail+8).toNat = H.tail.toNat+8 := toNat_add_small (c:=8) (by unfold Memory.userLimit at low; omega)
  exact NumDisjoint.within (within_refl _) (show Within (H.tail+8,8) (H.tail,areaHeader) from
    ⟨by dsimp only; rw [off]; omega,by dsimp only; rw [off]; unfold areaHeader; omega⟩) away


set_option maxHeartbeats 2000000 in
/-- **From block 33 to the return**, the area linked by a store of `p` at `a₃`. -/
theorem area_from33 {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {H₁ : HeapState}
    {p : BitVec 64} {regs : List Region} {cnt : Nat} {b' : BitVec 64} {v v₂ : Regs} {z : KernelData}
    (h : AtTail c H₁ p regs cnt b' v z) {a₃ : BitVec 64}
    (e4 : v₂[4] = v[4]) (e13 : v₂[13] = v[13]) (e14 : v₂[14] = v[14]) (e15 : v₂[15] = v[15])
    (e39 : v₂[39] = v[39]) (e53 : v₂[53] = v[53]) (e5 : word v₂ 5 = p)
    (wa : Writable c.E.code z a₃ 8)
    (af : ∀ f ∈ H₁.fieldsWithout [], NumDisjoint f.range (a₃, 8))
    (ap : NumDisjoint (a₃, 8) (p, 4096))
    (ac : a₃ = ctxAddr + BitVec.ofNat 64 0x38 ∨ NumDisjoint (a₃, 8) (ctxAddr, ctxSize))
    (awin : NumDisjoint (a₃, 8) (amScratchBase c, amDepth + 8)) (atp : NumDisjoint (c.tp, 8) (a₃, 8))
    (acov : Within (a₃, 8) (ctxAddr, ctxSize) ∨ ∃ r ∈ c.H.regions, Within (a₃, 8) r.range)
    (links : ∀ w, AmRange c.H w → NumDisjoint w (a₃,8)) :
    ∃ o, ExecWithin image 30 (blk 33 Fn.__malloc_alloc_meta.b33 v₂
      (memStore (take2 z v) a₃ p) []) o ∧ AmHeapPost c o (newHeap H₁ p regs cnt b') := by
  have code := pre.code
  have hm := h.mem
  have inj := h.inj
  -- arithmetic
  have c0 := ctxAddr_toNat
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by have := pre.stack.1; unfold amDepth at this; exact this)
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have lowP := h.areaRW.1.1
  have e16 : (p + 16).toNat = p.toNat + 16 := toNat_add_small (c := 16) (by unfold Memory.userLimit at lowP; omega)
  have e24 : (p + 24).toNat = p.toNat + 24 := toNat_add_small (c := 24) (by unfold Memory.userLimit at lowP; omega)
  have e0' : (ctxAddr + BitVec.ofNat 64 0).toNat = 0x417400 + 0 := ctxAt_toNat _ (by decide)
  have e18' : (ctxAddr + BitVec.ofNat 64 0x18).toNat = 0x417400 + 0x18 := ctxAt_toNat _ (by decide)
  have e20' : (ctxAddr + BitVec.ofNat 64 0x20).toNat = 0x417400 + 0x20 := ctxAt_toNat _ (by decide)
  have e28' : (ctxAddr + BitVec.ofNat 64 0x28).toNat = 0x417400 + 0x28 := ctxAt_toNat _ (by decide)
  have e40' : (ctxAddr + BitVec.ofNat 64 0x40).toNat = 0x417400 + 0x40 := ctxAt_toNat _ (by decide)
  have e48' : (ctxAddr + BitVec.ofNat 64 0x48).toNat = 0x417400 + 0x48 := ctxAt_toNat _ (by decide)
  have pctx := h.pctx
  have pwin := h.pwin
  have ptp := h.ptp
  have sa := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).1
  have ta := (pre.scratchApart (c.tp, 8) (by simp)).1
  have low₃ := wa.1
  have a₃n : a₃.toNat = 0x417400 + 0x38 ∨ a₃.toNat + 8 ≤ 0x417400 ∨ 0x417400 + 0x3a0 ≤ a₃.toNat := by
    rcases ac with h' | h'
    · exact .inl (by rw [h']; exact ctxAt_toNat _ (by decide))
    · simp only [NumDisjoint, c0, ctxSize] at h'; omega
  simp only [NumDisjoint, c0, ctxSize, tb, amDepth] at pctx pwin ptp sa ta awin atp ap
  have ul : 0x417400 + 0x3a0 ≤ Memory.userLimit := by unfold Memory.userLimit; omega
  -- the memories of blocks 31 and 32/44
  have ez₁ : take2 z v = memStore (memStore z (ctxAddr + BitVec.ofNat 64 0x28) (BitVec.ofNat 64 cnt))
      (ctxAddr + BitVec.ofNat 64 0x48) (p + 4096) := by
    simp only [take2, h.r12, h.r5]
  rw [ez₁]
  let z₁ := memStore (memStore z (ctxAddr + BitVec.ofNat 64 0x28) (BitVec.ofNat 64 cnt))
      (ctxAddr + BitVec.ofNat 64 0x48) (p + 4096)
  let m₃ := memStore z₁ a₃ p
  have sz₁ : Memory.space z₁ = Memory.space z := by simp [z₁]
  have sm₃ : Memory.space m₃ = Memory.space z := by simp [m₃, z₁]
  have lsec : memLoad z (ctxAddr + BitVec.ofNat 64 0) 64 = H₁.ctx.secret :=
    ctx_load hm (by simp [HeapState.ctxFields])
  have lsec₃ : memLoad m₃ (ctxAddr + BitVec.ofNat 64 0) 64 = H₁.ctx.secret := by
    rw [load_store_apart inj sz₁ (by rw [e0']; omega) low₃ (by simp only [NumDisjoint, e0']; omega),
      load_store_apart inj (by simp) (by rw [e0']; omega) (by rw [e48']; omega)
        (by simp only [NumDisjoint, e0', e48']; omega),
      load_store_apart inj rfl (by rw [e0']; omega) (by rw [e28']; omega)
        (by simp only [NumDisjoint, e0', e28']; omega), lsec]
  have rwc : ∀ (o : Nat), o + 8 ≤ ctxSize →
      Readable z (ctxAddr + BitVec.ofNat 64 o) 8 ∧ Writable image.code z (ctxAddr + BitVec.ofNat 64 o) 8 := by
    intro o ho; rw [← code]; exact ctx_rw hm ho
  have pw : ∀ (o n : Nat), o + n ≤ 4096 → Readable z (p + BitVec.ofNat 64 o) n ∧
      Writable image.code z (p + BitVec.ofNat 64 o) n := by
    intro o n hon
    have e : (p + BitVec.ofNat 64 o).toNat = p.toNat + o :=
      toNat_add_small (by unfold Memory.userLimit at lowP; omega)
    rw [← code]
    exact ⟨h.areaRW.1.sub (by rw [e]; omega) (by rw [e]; omega), h.areaRW.2.sub (by rw [e]; omega) (by rw [e]; omega)⟩
  have p0 : p + BitVec.ofNat 64 0 = p := by simp
  have p16 : p + BitVec.ofNat 64 16 = p + 16 := rfl
  have p24 : p + BitVec.ofNat 64 24 = p + 24 := rfl
  -- block 33
  have wrm₃ : ∀ {a : BitVec 64} {n : Nat}, Writable image.code z a n → Writable image.code m₃ a n :=
    fun hw => ((hw.memStore _ _).memStore _ _).memStore _ _
  have rdm₃ : ∀ {a : BitVec 64} {n : Nat}, Readable z a n → Readable m₃ a n :=
    fun hr => ((hr.memStore _ _).memStore _ _).memStore _ _
  have t2 : memLoad (link2 m₃ v₂) (ctxAddr + BitVec.ofNat 64 64) 64 = word v₂ 5 := by
    simp only [link2, e5]
    rw [load_store_apart (inj.of_space (by simp [m₃, z₁])) rfl (by rw [e40']; omega) (by omega)
        (by simp only [NumDisjoint, e40']; omega),
      memLoad_memStore_kernel image.code m₃ _ (by decide) (by decide) _ (wrm₃ (rwc 0x40 (by decide)).2)]
  have t3 : memLoad (link3 m₃ v₂) (ctxAddr + BitVec.ofNat 64 64) 64 = word v₂ 5 := by
    simp only [link3]
    rw [load_store_apart (inj.of_space (by simp [link2, m₃, z₁])) rfl (by rw [e40']; omega)
        (by rw [e5, e16]; omega) (by simp only [NumDisjoint, e40', e5, e16]; omega), t2]
  obtain ⟨v₃, st33, e0₃, e3₃, k₃⟩ := b33_step v₂ m₃ [] (rdm₃ (rwc 0 (by decide)).1)
    (wrm₃ (rwc 0x40 (by decide)).2) (rdm₃ (rwc 0x40 (by decide)).1)
    (by rw [e5, ← p0]; exact wrm₃ (pw 0 8 (by decide)).2)
    (by rw [e5, ← p16]; exact wrm₃ (pw 16 4 (by decide)).2) t2 t3
  -- block 15
  have e3₃' : word v₃ 3 = p + 24 := by rw [e3₃, e5]
  have wrl : ∀ {a : BitVec 64} {n : Nat}, Writable image.code z a n → Writable image.code (link3 m₃ v₂) a n :=
    fun hw => (((wrm₃ hw).memStore _ _).memStore _ _).memStore _ _
  obtain ⟨v₄, st15, k₄⟩ := b15_step v₃ (link3 m₃ v₂) [] (wrl (rwc 0x20 (by decide)).2)
    (wrl (rwc 0x18 (by decide)).2) (by rw [e3₃', ← p24]; exact wrl (pw 24 16 (by decide)).2)
  have efin : issue3 (link3 m₃ v₂) v₃ = areaRun z p a₃ H₁.ctx.secret cnt := by
    simp only [issue3, link3, link2, e0₃, e3₃', e5, lsec₃, areaRun, m₃, z₁]
  rw [efin] at st15
  -- the run's kept bytes
  have kb : KeptBytes z (areaRun z p a₃ H₁.ctx.secret cnt)
      ([(ctxAddr + BitVec.ofNat 64 0x28, 8)] ++ [(ctxAddr + BitVec.ofNat 64 0x48, 8)] ++ [(a₃, 8)] ++
        [(ctxAddr + BitVec.ofNat 64 0x40, 8)] ++ [(p, 8)] ++ [(p + 16, 4)] ++
        [(ctxAddr + BitVec.ofNat 64 0x20, 8)] ++ [(ctxAddr + BitVec.ofNat 64 0x18, 8)] ++ [(p + 24, 16)]) :=
    ((((((((KeptBytes.store z _ (BitVec.ofNat 64 cnt)).trans (KeptBytes.store _ _ (p + 4096))).trans
      (KeptBytes.store _ a₃ p)).trans (KeptBytes.store _ _ p)).trans (KeptBytes.store _ p H₁.ctx.secret)).trans
      (KeptBytes.store _ (p + 16) (101 : BitVec 32))).trans (KeptBytes.store _ _ (100 : BitVec 64))).trans
      (KeptBytes.store _ _ (p + 24 + 40))).trans (KeptBytes.store _ (p + 24) (0 : BitVec 128))
  -- every store, as a range
  have ranges : ∀ w ∈ ([(ctxAddr + BitVec.ofNat 64 0x28, 8)] ++ [(ctxAddr + BitVec.ofNat 64 0x48, 8)] ++
        [(a₃, 8)] ++ [(ctxAddr + BitVec.ofNat 64 0x40, 8)] ++ [(p, 8)] ++ [(p + 16, 4)] ++
        [(ctxAddr + BitVec.ofNat 64 0x20, 8)] ++ [(ctxAddr + BitVec.ofNat 64 0x18, 8)] ++ [(p + 24, 16)]),
      w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (c.tp, 8) w ∧
      NumDisjoint (c.call.rsp - BitVec.ofNat 64 24, 32) w ∧ Writable c.E.code z w.1 w.2 ∧
      ((∃ u ∈ amWrites c, Within w u) ∨ ∃ r ∈ c.H.regions ++ (newHeap H₁ p regs cnt b').regions,
        Within w r.range) := by
    obtain ⟨prov, hreg⟩ := h.areaReg
    have inArea : ∀ (o n : Nat), o + n ≤ 4096 → ∃ r ∈ c.H.regions ++ (newHeap H₁ p regs cnt b').regions,
        Within (p + BitVec.ofNat 64 o, n) r.range := by
      intro o n hon
      have e : (p + BitVec.ofNat 64 o).toNat = p.toNat + o :=
        toNat_add_small (by unfold Memory.userLimit at lowP; omega)
      exact ⟨_, List.mem_append_right _ hreg, by simp only [Within, Region.range, e]; omega⟩
    have inCtx : ∀ (o : Nat), o + 8 ≤ ctxSize → ∃ u ∈ amWrites c, Within (ctxAddr + BitVec.ofNat 64 o, 8) u :=
      fun o ho => ⟨(ctxAddr, ctxSize), by simp [amWrites], within_ctx ho⟩
    intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · refine ⟨by dsimp only; rw [e28']; omega, by simp only [NumDisjoint, e28']; omega,
        by simp only [NumDisjoint, e28', t24]; omega, by rw [code]; exact (rwc 0x28 (by decide)).2,
        .inl (inCtx 0x28 (by decide))⟩
    · refine ⟨by dsimp only; rw [e48']; omega, by simp only [NumDisjoint, e48']; omega,
        by simp only [NumDisjoint, e48', t24]; omega, by rw [code]; exact (rwc 0x48 (by decide)).2,
        .inl (inCtx 0x48 (by decide))⟩
    · refine ⟨by dsimp only; omega, by simp only [NumDisjoint]; omega,
        by simp only [NumDisjoint, t24]; omega, wa, ?_⟩
      rcases acov with hc | ⟨r, hr, hw'⟩
      · exact .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], hc⟩
      · exact .inr ⟨r, List.mem_append_left _ hr, hw'⟩
    · refine ⟨by dsimp only; rw [e40']; omega, by simp only [NumDisjoint, e40']; omega,
        by simp only [NumDisjoint, e40', t24]; omega, by rw [code]; exact (rwc 0x40 (by decide)).2,
        .inl (inCtx 0x40 (by decide))⟩
    · refine ⟨by dsimp only; omega, by simp only [NumDisjoint]; omega,
        by simp only [NumDisjoint, t24]; omega, by rw [code, ← p0]; exact (pw 0 8 (by decide)).2, .inr ?_⟩
      have := inArea 0 8 (by decide); rwa [p0] at this
    · refine ⟨by dsimp only; rw [e16]; omega, by simp only [NumDisjoint, e16]; omega,
        by simp only [NumDisjoint, e16, t24]; omega, by rw [code, ← p16]; exact (pw 16 4 (by decide)).2,
        .inr (inArea 16 4 (by decide))⟩
    · refine ⟨by dsimp only; rw [e20']; omega, by simp only [NumDisjoint, e20']; omega,
        by simp only [NumDisjoint, e20', t24]; omega, by rw [code]; exact (rwc 0x20 (by decide)).2,
        .inl (inCtx 0x20 (by decide))⟩
    · refine ⟨by dsimp only; rw [e18']; omega, by simp only [NumDisjoint, e18']; omega,
        by simp only [NumDisjoint, e18', t24]; omega, by rw [code]; exact (rwc 0x18 (by decide)).2,
        .inl (inCtx 0x18 (by decide))⟩
    · refine ⟨by dsimp only; rw [e24]; omega, by simp only [NumDisjoint, e24]; omega,
        by simp only [NumDisjoint, e24, t24]; omega, by rw [code, ← p24]; exact (pw 24 16 (by decide)).2,
        .inr (inArea 24 16 (by decide))⟩
  -- the epilogue
  have g4 (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h23 : i ≠ 23) : v₄[i] = v₂[i] := by
    rw [k₄ i hi h0 h23, k₃ i hi h0 h3]
  have fr₅ : AmFrame c.call v₄ (areaRun z p a₃ H₁.ctx.secret cnt) :=
    (h.frame.regs ((g4 4 (by decide) (by decide) (by decide) (by decide)).trans e4)
      ((g4 13 (by decide) (by decide) (by decide) (by decide)).trans e13)
      ((g4 14 (by decide) (by decide) (by decide) (by decide)).trans e14)
      ((g4 15 (by decide) (by decide) (by decide) (by decide)).trans e15)
      ((g4 39 (by decide) (by decide) (by decide) (by decide)).trans e39)
      ((g4 53 (by decide) (by decide) (by decide) (by decide)).trans e53)).kept kb inj (by omega)
      fun w hw => ⟨(ranges w hw).1, (ranges w hw).2.2.1⟩
  obtain ⟨o, ex5, ret, store, res⟩ := am_return fr₅
  have r3 : word o.values 0 = p + 24 := by
    rw [res, show word v₄ 3 = word v₃ 3 from congrArg (Value.get 64) (k₄ 3 (by decide) (by decide) (by decide)),
      e3₃']
  have pos : 0 < (linkArea H₁ p regs cnt (p + 4096) b').ctx.availMetaCount := by
    show 0 < areaSlots; decide
  refine ⟨o, ((ExecWithin.step func_am (N := 12) (by decide) (by decide) st33
    (ExecWithin.step func_am (N := 8) (by decide) (by decide) st15 ex5))).mono (by omega),
    ⟨ret, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.placement,h.coverage⟩⟩
  · rw [store]
    exact ⟨HeapWF.issueAvail h.wf pos, HeapMem.ofNewArea h.layout hm inj h.areaRW h.pctx h.page wa af ap ac,
      h.data.of_kept kb⟩
  · rw [store]; exact inj.of_space kb.space
  · rw [store]; exact h.errno.of_kept kb inj fun w hw => ⟨(ranges w hw).1, (ranges w hw).2.1⟩
  · rw [store]
    exact h.sofar.then_kept kb inj h.sys.files (h.sys.space.imp fun _ h => h.1) (fun w hw => (ranges w hw).2.2.2.1)
      (fun w hw => (ranges w hw).2.2.2.2)
  · rw [store]; exact h.sys.of_kept kb
  · exact h.base
  · exact h.pages
  · rw [r3]
    refine ⟨h.metas, h.slots, h.rings, h.init, h.groupsOut, h.groupsIn, .inl ?_, fun _ => ⟨?_, ?_, ?_⟩,
      linkArea_holds h.wf h.areas⟩
    · show H₁.frees.map _ = c.H.frees.map _
      rw [h.frees]
    · exact availMeta_areaSlot h.wf pos
    · exact issueAvail_issued h.wf pos
    · exact availMeta_fresh h.wf pos
  · intro _
    rw [r3, store]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      (by rw [← p24]; exact ((((((((((pw 24 16 (by decide)).2.memStore _ _).memStore _ _).memStore _ _).memStore _ _).memStore _ _).memStore _ _).memStore _ _).memStore _ _)))
  · rw [store]
    apply h.bytes.trans (AmBytes.kept pre.inv.1 inj kb (fun u hu => (ranges u hu).1) ?_)
    intro w hw u hu
    have ctx (off n : Nat) (fit : off+n≤ctxSize) :=
      NumDisjoint.within (within_refl _) (within_ctx (off:=off) (n:=n) fit) (hw.apartCtx pre.inv.1)
    have page (off n : Nat) (fit : off+n≤4096) :
        NumDisjoint w (p+BitVec.ofNat 64 off,n) := by
      have addr : (p+BitVec.ofNat 64 off).toNat = p.toNat+off :=
        toNat_add_small (by unfold Memory.userLimit at lowP; omega)
      apply NumDisjoint.within (within_refl _) _ (h.separatePage pre hw)
      constructor <;> dsimp only <;> rw [addr] <;> omega
    simp only [List.mem_append,List.mem_singleton] at hu
    rcases hu with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact ctx _ _ (by decide)
    · exact ctx _ _ (by decide)
    · exact links _ hw
    · exact ctx _ _ (by decide)
    · simpa only [p0] using page 0 8 (by decide)
    · exact page 16 4 (by decide)
    · exact ctx _ _ (by decide)
    · exact ctx _ _ (by decide)
    · exact page 24 16 (by decide)



set_option maxHeartbeats 1000000 in
/-- **The tail run**: from block 31 to the return with the new area's first slot. -/
theorem area_tail {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {H₁ : HeapState}
    {p : BitVec 64} {regs : List Region} {cnt : Nat} {b' : BitVec 64} {v : Regs} {z : KernelData}
    (h : AtTail c H₁ p regs cnt b' v z) :
    ∃ o, ExecWithin image 50 (blk 31 Fn.__malloc_alloc_meta.b31 v z []) o ∧
      AmHeapPost c o (newHeap H₁ p regs cnt b') := by
  have code := pre.code
  have hm := h.mem
  have inj := h.inj
  have c0 := ctxAddr_toNat
  have rwc : ∀ (o : Nat), o + 8 ≤ ctxSize →
      Readable z (ctxAddr + BitVec.ofNat 64 o) 8 ∧ Writable image.code z (ctxAddr + BitVec.ofNat 64 o) 8 := by
    intro o ho; rw [← code]; exact ctx_rw hm ho
  have e40 : (ctxAddr + BitVec.ofNat 64 40).toNat = 0x417400 + 40 := ctxAt_toNat _ (by decide)
  have e72 : (ctxAddr + BitVec.ofNat 64 72).toNat = 0x417400 + 72 := ctxAt_toNat _ (by decide)
  have e64 : (ctxAddr + BitVec.ofNat 64 64).toNat = 0x417400 + 64 := ctxAt_toNat _ (by decide)
  have e56 : (ctxAddr + BitVec.ofNat 64 56).toNat = 0x417400 + 56 := ctxAt_toNat _ (by decide)
  have ul : 0x417400 + 0x3a0 ≤ Memory.userLimit := by unfold Memory.userLimit; omega
  obtain ⟨v₁, st31, e0₁, k₁⟩ := b31_step v z [] (rwc 40 (by decide)).2 (rwc 72 (by decide)).2
    (rwc 64 (by decide)).1
  have ltail : memLoad z (ctxAddr + BitVec.ofNat 64 64) 64 = H₁.tail :=
    ctx_load hm (by simp [HeapState.ctxFields, HeapState.tail])
  have lt2 : memLoad (take2 z v) (ctxAddr + BitVec.ofNat 64 64) 64 = H₁.tail := by
    simp only [take2]
    rw [load_store_apart (inj.of_space (by simp)) rfl (by rw [e64]; omega) (by rw [e72]; omega)
        (by simp only [NumDisjoint, e64, e72]; omega),
      load_store_apart inj rfl (by rw [e64]; omega) (by rw [e40]; omega)
        (by simp only [NumDisjoint, e64, e40]; omega), ltail]
  rw [lt2] at st31 e0₁
  have g1 (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h19 : i ≠ 19) : v₁[i] = v[i] := k₁ i hi h0 h19
  have w5₁ : word v₁ 5 = p := by
    rw [show word v₁ 5 = word v 5 from congrArg (Value.get 64) (g1 5 (by decide) (by decide) (by decide)), h.r5]
  have sa := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).1
  have ta := (pre.scratchApart (c.tp, 8) (by simp)).1
  by_cases ht : H₁.tail = 0
  · rw [if_pos ht] at st31
    have w56 : Writable image.code (take2 z v) (ctxAddr + BitVec.ofNat 64 56) 8 :=
      ((rwc 56 (by decide)).2.memStore _ _).memStore _ _
    obtain ⟨v₂, st44, k₂⟩ := b44_step v₁ (take2 z v) [] w56
    rw [w5₁] at st44
    have c56 : Within (ctxAddr + BitVec.ofNat 64 0x38, 8) (ctxAddr, ctxSize) := within_ctx (by decide)
    obtain ⟨o, ex, post⟩ := area_from33 pre h (v₂ := v₂) (a₃ := ctxAddr + BitVec.ofNat 64 0x38)
      ((k₂ 4 (by decide)).trans (g1 4 (by decide) (by decide) (by decide)))
      ((k₂ 13 (by decide)).trans (g1 13 (by decide) (by decide) (by decide)))
      ((k₂ 14 (by decide)).trans (g1 14 (by decide) (by decide) (by decide)))
      ((k₂ 15 (by decide)).trans (g1 15 (by decide) (by decide) (by decide)))
      ((k₂ 39 (by decide)).trans (g1 39 (by decide) (by decide) (by decide)))
      ((k₂ 53 (by decide)).trans (g1 53 (by decide) (by decide) (by decide)))
      (by rw [show word v₂ 5 = word v₁ 5 from congrArg (Value.get 64) (k₂ 5 (by decide)), w5₁])
      (by rw [code]; exact (rwc 56 (by decide)).2)
      (fun f hf => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ c56 (h.layout.fieldsWithout_ctx hf))
      (NumDisjoint.within c56 ⟨Nat.le_refl _, Nat.le_refl _⟩ h.pctx.symm)
      (.inl rfl) (NumDisjoint.within c56 ⟨Nat.le_refl _, Nat.le_refl _⟩ sa.symm)
      (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ c56 ta) (.inl c56)
      (fun w hw => NumDisjoint.within (within_refl _) c56 (hw.apartCtx pre.inv.1))
    exact ⟨o, ((ExecWithin.step func_am (N := 8) (by decide) (by decide) st31
      (ExecWithin.step func_am (N := 8) (by decide) (by decide) st44 ex))).mono (by omega), post⟩
  · rw [if_neg ht] at st31
    obtain ⟨wt, ft, pt, ct, wint, tpt, r, hr, wr⟩ := h.tailNext ht
    obtain ⟨v₂, st32, k₂⟩ := b32_step v₁ (take2 z v) []
      (by rw [e0₁, ← code]; exact (wt.memStore _ _).memStore _ _)
    rw [e0₁, w5₁] at st32
    obtain ⟨o, ex, post⟩ := area_from33 pre h (v₂ := v₂) (a₃ := H₁.tail + 8)
      ((k₂ 4 (by decide)).trans (g1 4 (by decide) (by decide) (by decide)))
      ((k₂ 13 (by decide)).trans (g1 13 (by decide) (by decide) (by decide)))
      ((k₂ 14 (by decide)).trans (g1 14 (by decide) (by decide) (by decide)))
      ((k₂ 15 (by decide)).trans (g1 15 (by decide) (by decide) (by decide)))
      ((k₂ 39 (by decide)).trans (g1 39 (by decide) (by decide) (by decide)))
      ((k₂ 53 (by decide)).trans (g1 53 (by decide) (by decide) (by decide)))
      (by rw [show word v₂ 5 = word v₁ 5 from congrArg (Value.get 64) (k₂ 5 (by decide)), w5₁])
      wt ft pt (.inr ct) wint tpt (.inr ⟨r, hr, wr⟩) (fun _ hw => h.separateNext pre ht hw)
    exact ⟨o, ((ExecWithin.step func_am (N := 8) (by decide) (by decide) st31
      (ExecWithin.step func_am (N := 8) (by decide) (by decide) st32 ex))).mono (by omega), post⟩

end ProvableZdr.Mallocng.AM
