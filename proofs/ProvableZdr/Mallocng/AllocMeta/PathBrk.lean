import ProvableZdr.Mallocng.AllocMeta.PageEffect
import ProvableZdr.Mallocng.AllocMeta.BrkGrow

/-!
# `alloc_meta`'s `brk` path (v)

At block 16 with no area in the reserve (`AtNew`), `alloc_meta` tries the break. With `ctx.brk` set
(neither 0 nor -1), block 24 makes `brk(ctx.brk + 4096)`; a growth (`grow_after`) gives the area at
the old break, and block 40 stores the new break: the area's tail (`grow24_tail`, `AtTail`).
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.Basic.Space (Outside)

/-! ## Mapped and unmapped bytes -/

/-- A readable byte is mapped. -/
theorem mapped_of_readable {m : KernelData} {a : BitVec 64} {n : Nat} (h : Readable m a n) :
    ∀ i < n, (Memory.space m).mappingAt? (a.toNat + i) ≠ none := by
  intro i hi e
  obtain ⟨mp, hmp, -⟩ := h.2 i hi
  rw [e] at hmp; cases hmp

/-- **Mapped bytes and unmapped bytes are numerically apart.** -/
theorem disjoint_of_unmapped {m : KernelData} {a b : BitVec 64} {n k : Nat}
    (ha : ∀ i < n, (Memory.space m).mappingAt? (a.toNat + i) ≠ none)
    (hb : ∀ j < k, (Memory.space m).mappingAt? (b.toNat + j) = none) (hn : 0 < n) (hk : 0 < k) :
    NumDisjoint (a, n) (b, k) := by
  unfold NumDisjoint
  dsimp only
  by_cases h1 : a.toNat + n ≤ b.toNat
  · exact .inl h1
  by_cases h2 : b.toNat + k ≤ a.toNat
  · exact .inr h2
  exfalso
  have h1' : b.toNat < a.toNat + n := Nat.lt_of_not_le h1
  have h2' : a.toNat < b.toNat + k := Nat.lt_of_not_le h2
  by_cases hab : a.toNat ≤ b.toNat
  · have hi : b.toNat - a.toNat < n := by omega
    have := ha (b.toNat - a.toNat) hi
    rw [show a.toNat + (b.toNat - a.toNat) = b.toNat + 0 by omega, hb 0 hk] at this
    exact this rfl
  · have hj : a.toNat - b.toNat < k := by omega
    have := hb (a.toNat - b.toNat) hj
    rw [show b.toNat + (a.toNat - b.toNat) = a.toNat + 0 by omega] at this
    exact ha 0 hn this

/-- A fresh brk or mmap extent is separated from every retained address, including
an empty retained range whose first byte was mapped on entry. -/
theorem _root_.ProvableZdr.Mallocng.HeapPre.keepApartFresh {c args m depth request} (pre : HeapPre c args m depth request)
    {k : ProvableZdr.Llama2c.Range} (hk : k ∈ c.keep) {b : BitVec 64} {n : Nat} (positive : 0 < n)
    (fresh : ∀ j < n, (Memory.space m).mappingAt? (b.toNat + j) = none) :
    NumDisjoint (keepRange k) (b,n) :=
  disjoint_of_unmapped (mapped_of_readable (pre.keepMappedAtLeastOne k hk)) fresh (by omega) positive

/-! ## Storing the break -/

/-- **The new break stored** (`ctx.brk` at `ctx + 0x398`) keeps the heap in memory. -/
theorem HeapMem.setBrk {E : HeapEnv} {H : HeapState} {m : KernelData} (hwf : HeapLayout E H)
    (hmem : HeapMem E m H) (hinj : AllInjective m) (val : BitVec 64) :
    HeapMem E (memStore m (ctxAddr + BitVec.ofNat 64 920) val) { H with ctx := { H.ctx with brk := val } } := by
  have w : CtxWord 920 := by unfold CtxWord ctxSize; omega
  have rw₁ : Readable m ctxAddr ctxSize ∧ Writable E.code m ctxAddr ctxSize := hmem.ctxRW
  have hk : KeptBytes m (memStore m (ctxAddr + BitVec.ofNat 64 920) val) [(ctxAddr, ctxSize)] := by
    have e := ctxWord_toNat w
    have lo : ctxAddr.toNat + ctxSize ≤ Memory.userLimit := by
      rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega
    refine (KeptBytes.refl m _).extend (KeptBytes.store m _ _) (List.mem_singleton_self _) ?_ ?_ lo <;>
      simp only [e, ctxAddr_toNat, ctxSize] <;> omega
  have old (f : Field) (hf : f ∈ H.ctxFields) (h920 : f.addr ≠ ctxAddr + BitVec.ofNat 64 920) :
      f.Holds (memStore m (ctxAddr + BitVec.ofNat 64 920) val) := by
    have hfH : f ∈ H.fields := by
      unfold HeapState.fields; simp only [List.mem_append, hf, true_or, or_true]
    exact ctxStore_keeps hf (hmem.fields f hfH) w h920 _ hinj
  refine HeapMem.withCtx hwf hmem hinj _ (.inl rfl) hk ?_
  intro f hf
  unfold HeapState.ctxFields at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hf
  rcases hf with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h <;> try subst h
  all_goals first
    | exact ctxStore_new rw₁ w _
    | exact old _ (by simp [HeapState.ctxFields, HeapState.freeHead, HeapState.freeAddrs, HeapState.tail])
        (ctx_ne (by decide) (by decide) (by decide))
    | exact old _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
        (ctx_ne (by omega) (by decide) (by omega))

/-! ## The state at block 16 -/

/-- **The state at block 16** when a new area is needed (no slot left): as `AtRes`, without a
reserve. -/
structure AtNew (c : HeapCall) (Hm : HeapState) (v : Regs) (z : KernelData) : Prop where
  frame : AmFrame c.call v z
  wf : HeapWF c.E Hm
  mem : HeapMem c.E z Hm
  data : HeapData c.E z Hm
  sys : HeapSys z
  inj : AllInjective z
  errno : ErrnoOk c.E z c.tp
  sofar : HeapFrameW c.H (amWrites c) c.call.mem z Hm
  win : Readable z (amScratchBase c) amDepth ∧ Writable c.E.code z (amScratchBase c) amDepth
  apart : ∀ w ∈ [(c.tp, 8), (errnoAddr c.tp, 4), (amScratchBase c, amDepth + 8)],
    ∀ r ∈ Hm.regions, NumDisjoint r.range w
  cover : ∀ r ∈ c.H.regions, r ∈ Hm.regions
  init : Hm.ctx.initDone = 1
  avail : Hm.ctx.availMetaCount = 0
  rbx : word v 3 = 0
  metas : Hm.metas = c.H.metas
  slots : Hm.slots = c.H.slots
  rings : Hm.rings = c.H.rings
  frees : Hm.frees = c.H.frees
  base : Hm.dataBase = c.H.dataBase
  groupsOut : ∀ g ∈ Hm.regions, (∃ o, g.kind = .group o) → g ∈ c.H.regions
  pages : Hm.dataPages ≤ c.H.dataPages
  areas : Hm.areas = c.H.areas
  resOld : ∀ r ∈ Hm.regions, r.kind = .reserve → r ∈ c.H.regions
  bytes : AmBytes c.H c.call.mem z
  placement : AmPlacement c.H c.call.mem Hm.regions

/-- An existing group page or issued metadata slot is already readable before
the anonymous mapping. Growth takes place only on previously unmapped pages. -/
theorem AtNew.readProtected {c J v z w} (h : AtNew c J v z) (hw : AmRange c.H w) : Readable z w.1 w.2 := by
  cases hw with
  | group member kind sub =>
    exact (h.mem.rw _ (h.cover _ member) (by rw [kind]; rfl)).1.sub sub.1 sub.2
  | held issued _ sub =>
    obtain ⟨a,member,k,hk,e,_⟩ := issued
    obtain ⟨r,hr,kind,part,_⟩ := h.wf.layout.slot_region (show AreaSlot J _ from ⟨a,h.areas ▸ member,k,hk,e⟩)
    apply (h.mem.rw _ hr (by rw [kind]; rfl)).1.sub (Nat.le_trans part.1 sub.1)
    exact Nat.le_trans sub.2 part.2

theorem ctxBytes {E H z z'} (wf : HeapWF E H) (inj : ProvableZdr.Llama2c.AllInjective z)
    {W : List ProvableZdr.Llama2c.Range} (kb : KeptBytes z z' W) (inside : ∀ u ∈ W,Within u (ctxAddr,ctxSize)) :
    AmBytes H z z' := by
  have bound : ctxAddr.toNat + ctxSize ≤ Memory.userLimit := by decide
  apply AmBytes.kept wf inj kb (fun u hu => Nat.le_trans (inside u hu).2 bound)
  exact fun w hw u hu => NumDisjoint.within (within_refl _) (inside _ hu) (hw.apartCtx wf)

theorem breakBytes {E H z z'} (wf : HeapWF E H) (inj : ProvableZdr.Llama2c.AllInjective z)
    (kb : KeptBytes z z' [(ctxAddr + BitVec.ofNat 64 920,8)]) : AmBytes H z z' :=
  ctxBytes wf inj kb fun _ hu => (List.mem_singleton.mp hu) ▸ within_ctx (by decide)

/-- With a reserve, the state at block 18. -/
theorem AtNew.toRes {c : HeapCall} {Hm : HeapState} {v : Regs} {z : KernelData} (h : AtNew c Hm v z)
    (res : 0 < Hm.ctx.availMetaAreaCount) (r5 : word v 5 = Hm.ctx.availMetaAreas) : AtRes c Hm v z :=
  ⟨h.frame, h.wf, h.mem, h.data, h.sys, h.inj, h.errno, h.sofar, h.win, h.apart, h.cover, h.init,
    h.avail, res, r5, h.rbx, h.metas, h.slots, h.rings, h.frees, h.base, h.groupsOut, h.pages, h.areas,
    (fun r hr hk => .inl (h.resOld r hr hk)), h.bytes, h.placement⟩

/-- The regions with a `brk` area at `b`. -/
abbrev brkRegs (Hm : HeapState) (b : BitVec 64) : List Region :=
  Hm.regions ++ [⟨b, 4096, .brk, .metaArea⟩]

/-- The bytes of the page at an aligned `b`. -/
theorem inPage {b : BitVec 64} (hb : b.toNat % 4096 = 0) (x : Nat) :
    ¬ Outside (b.toNat / 4096) 1 x ↔ b.toNat ≤ x ∧ x < b.toNat + 4096 := by
  unfold Outside BackingStore.pageSize; omega

set_option maxHeartbeats 4000000 in
/-- **The heap after a one-page `brk` growth at the old break `b` and the store of the new break.** -/
theorem grow24_heap {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z zz : KernelData} (h : AtNew c Hm v z) (hb : Hm.ctx.brk.toNat % 4096 = 0)
    (hs : 0x419000 ≤ Hm.ctx.brk.toNat)
    (hl : Hm.ctx.brk.toNat + 4096 ≤ LinuxUser.Syscalls.Memory.Range.taskSize)
    (hcur : (Memory.space z).programBreak.current = Hm.ctx.brk.toNat)
    (aft : AfterGrow z zz (Hm.ctx.brk.toNat / 4096) 1 (Hm.ctx.brk + 4096)) :
    let z₅ := memStore zz (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 4096)
    HeapMem c.E z₅ { Hm with
      regions := brkRegs Hm Hm.ctx.brk
      ctx := { Hm.ctx with brk := Hm.ctx.brk + 4096 } } ∧
    HeapData c.E z₅ (newHeap Hm Hm.ctx.brk (brkRegs Hm Hm.ctx.brk) 0 (Hm.ctx.brk + 4096)) ∧
    HeapSys z₅ ∧ AllInjective z₅ ∧ ErrnoOk c.E z₅ c.tp ∧
    HeapFrameW c.H (amWrites c) c.call.mem z₅ (newHeap Hm Hm.ctx.brk (brkRegs Hm Hm.ctx.brk) 0 (Hm.ctx.brk + 4096)) ∧
    (Readable z₅ Hm.ctx.brk 4096 ∧ Writable c.E.code z₅ Hm.ctx.brk 4096) ∧ AmBytes c.H c.call.mem z₅ ∧
      AmPlacement c.H c.call.mem (brkRegs Hm Hm.ctx.brk) := by
  intro z₅
  have code := pre.code
  have tsz : LinuxUser.Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
  have hu : Memory.userLimit = 2 ^ 47 := rfl
  have e4 : (Hm.ctx.brk + 4096).toNat = Hm.ctx.brk.toNat + 4096 := by
    rw [BitVec.toNat_add]; change (Hm.ctx.brk.toNat + 4096) % 2 ^ 64 = _; omega
  have chg := inPage hb
  -- a byte mapped before the call is off the page
  have off : ∀ x, (Memory.space z).mappingAt? x ≠ none → Outside (Hm.ctx.brk.toNat / 4096) 1 x := by
    intro x hx; exact Classical.byContradiction fun hc => hx (aft.was x hc)
  have offR : ∀ {a : BitVec 64} {n : Nat}, Readable z a n → ∀ i < n, ¬ ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 (a.toNat + i) :=
    fun hr i hi hn => hn (off _ (mapped_of_readable hr i hi))
  have offCode : ∀ x ∈ c.E.code, ¬ ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x.1.toNat := by
    intro x hx hn
    have := code_bounds x (code ▸ hx)
    exact hn (by unfold Outside BackingStore.pageSize; omega)
  have outW : ∀ x, OutsideAll [] x := fun _ _ hw => by cases hw
  -- the store of the break
  have w920 : Writable c.E.code zz (ctxAddr + BitVec.ofNat 64 920) 8 := by
    have := (ctx_rw h.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).2
    exact writable_through aft.cm this (offR (ctx_rw h.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).1) offCode
  have kb : KeptBytes zz z₅ [(ctxAddr + BitVec.ofNat 64 920, 8)] := KeptBytes.store zz _ _
  have injz : AllInjective zz := aft.inj
  -- the heap at the reply
  have hm1 : HeapMem c.E zz Hm := by
    refine ⟨fun f hf => cm_holds aft.cm (h.mem.fields f hf) (offR (h.mem.fields f hf).1)
      (fun i _ => outW _), fun r hr hrw => ?_, ?_⟩
    · obtain ⟨hrd, hwr⟩ := h.mem.rw r hr hrw
      exact ⟨cm_readable aft.cm hrd (offR hrd), writable_through aft.cm hwr (offR hrd) offCode⟩
    · obtain ⟨hrd, hwr⟩ := h.mem.ctxRW
      exact ⟨cm_readable aft.cm hrd (offR hrd), writable_through aft.cm hwr (offR hrd) offCode⟩
  have hm2 := HeapMem.setBrk h.wf.layout hm1 injz (Hm.ctx.brk + 4096)
  -- the area's page
  have pageRW : Readable zz Hm.ctx.brk 4096 ∧ Writable c.E.code zz Hm.ctx.brk 4096 := by
    refine rw_of_page (by omega) injz (fun i hi => aft.page _ (by rw [chg]; omega)) fun x hx => ?_
    have := code_bounds x (code ▸ hx)
    exact ⟨by omega, by simp only [NumDisjoint]; omega⟩
  have areaRW : Readable z₅ Hm.ctx.brk 4096 ∧ Writable c.E.code z₅ Hm.ctx.brk 4096 :=
    ⟨pageRW.1.memStore _ _, pageRW.2.memStore _ _⟩
  -- the space after
  obtain ⟨sp, csp, okp, pbp, wpp⟩ := aft.space
  have cs₅ : z₅.currentSpace? = some sp := by obtain ⟨bb, hbb⟩ := kb.eq; rw [hbb]; exact csp
  have ms₅ : Memory.space z₅ = sp := by simp only [Memory.space, cs₅, Option.getD_some]
  have mzz : Memory.space zz = sp := by simp only [Memory.space, csp, Option.getD_some]
  have ms₅' : Memory.space z₅ = Memory.space zz := by rw [ms₅, mzz]
  obtain ⟨spz, cspz, -⟩ := h.sys.space
  have msz : Memory.space z = spz := by simp only [Memory.space, cspz, Option.getD_some]
  have fs₅ : z₅.fileSystem = z.fileSystem := by
    obtain ⟨bb, hbb⟩ := kb.eq; rw [hbb]; exact aft.cm.files.1
  have locOff : ∀ x, Outside (Hm.ctx.brk.toNat / 4096) 1 x →
      Memory.location (Memory.space z₅) x = Memory.location (Memory.space z) x := by
    intro x hx
    rw [ms₅']; simp only [Memory.location, AddressSpace.resolve, aft.cm.maps x (fun hc => hc hx)]
  have mapOff : ∀ x, Outside (Hm.ctx.brk.toNat / 4096) 1 x →
      (Memory.space z₅).mappingAt? x = (Memory.space z).mappingAt? x := by
    intro x hx; rw [ms₅']; exact aft.cm.maps x (fun hc => hc hx)
  have hfiles := h.sys.allocated.files
  refine ⟨⟨fun f hf => hm2.fields f hf, fun r hr hrw => ?_, hm2.ctxRW⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    HeapSys.of_kept aft.sys kb, injz.of_space kb.space, ?_, ?_, areaRW, ?protectBytes, ?placeOut⟩
  case placeOut =>
    apply h.placement.appendFresh h.sofar
    intro r hr x lo hi
    obtain rfl := List.mem_singleton.mp hr
    exact aft.was _ ((chg x).2 ⟨lo,hi⟩)
  case protectBytes =>
    apply (h.bytes.trans (protected_call pre aft.cm ?_)).trans (breakBytes pre.inv.1 injz kb)
    intro w hw i hi
    exact ⟨offR (h.readProtected hw) i hi, outW _⟩
  · rcases List.mem_append.1 hr with hr' | hr'
    · exact hm2.rw r hr' hrw
    · rw [List.mem_singleton] at hr'; subst hr'; exact areaRW
  · -- the data budget
    have b0 := h.data.budget
    show spaceDataPages (Memory.space z₅) ≤ Hm.dataBase +
      (((brkRegs Hm Hm.ctx.brk).map Region.dataPages).sum + Hm.spent)
    rw [List.map_append, List.sum_append, ms₅]
    unfold HeapState.dataPages at b0
    rw [msz] at wpp b0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Region.dataPages]
    omega
  · intro r hr x h1 h2 q o hq
    rw [fs₅]
    rcases List.mem_append.1 hr with hr' | hr'
    · obtain ⟨mp, hmp, -⟩ := h.data.regionsAnon r hr' x h1 h2
      have ox := off x (by rw [hmp]; exact Option.some_ne_none _)
      rw [locOff x ox] at hq
      exact h.data.noFile r hr' x h1 h2 q o hq
    · rw [List.mem_singleton] at hr'; subst hr'
      rw [ms₅'] at hq
      have hn := aft.newLoc x (by rw [chg]; exact ⟨h1, h2⟩) q o hq
      exact fun hin => absurd (hfiles q hin) (Nat.not_lt.2 hn)
  · intro r hr x h1 h2
    rcases List.mem_append.1 hr with hr' | hr'
    · obtain ⟨mp, hmp, hbk, hk⟩ := h.data.regionsAnon r hr' x h1 h2
      have ox := off x (by rw [hmp]; exact Option.some_ne_none _)
      exact ⟨mp, by rw [mapOff x ox]; exact hmp, hbk, hk⟩
    · rw [List.mem_singleton] at hr'; subst hr'
      obtain ⟨mp, hmp, hbk, hk, -⟩ := aft.page x (by rw [chg]; exact ⟨h1, h2⟩)
      exact ⟨mp, by rw [ms₅']; exact hmp, hbk, hk⟩
  · intro x hx
    refine ⟨(h.data.foreignMapped x hx).1, fun i hi => ?_⟩
    have m := (h.data.foreignMapped x hx).2 i hi
    rw [mapOff _ (off _ m)]; exact m
  · intro sp' hs'
    rw [cs₅] at hs'; cases hs'
    have hz := h.data.brk spz cspz
    rw [pbp, msz]
    rw [msz] at hcur
    refine ⟨hz.1, ?_, ?_, ?_, fun _ _ => rfl⟩
    · show spz.programBreak.start ≤ (Hm.ctx.brk + 4096).toNat; rw [e4]; omega
    · show (Hm.ctx.brk + 4096).toNat < 2 ^ 63; rw [e4]; omega
    · show (Hm.ctx.brk + 4096).toNat % 4096 = 0; rw [e4]; omega
  · -- errno
    have ez : ErrnoOk c.E zz c.tp := by
      refine ⟨cm_readable aft.cm h.errno.1 (offR h.errno.1), ?_,
        cm_readable aft.cm h.errno.2.2.1 (offR h.errno.2.2.1),
        writable_through aft.cm h.errno.2.2.2 (offR h.errno.2.2.1) offCode⟩
      rw [cm_load aft.cm (by have := h.errno.1.1; omega) (fun i hi => offR h.errno.1 i (by omega))
        (fun _ _ => outW _)]
      exact h.errno.2.1
    have ta := (pre.scratchApart (c.tp, 8) (by simp)).1
    have e920 := ctxWord_toNat (off := 920) (by unfold CtxWord ctxSize; omega)
    refine ez.of_kept kb injz fun w hw => ?_
    rw [List.mem_singleton] at hw; subst hw
    simp only [NumDisjoint, ctxAddr_toNat, ctxSize] at ta
    refine ⟨by rw [e920]; omega, ?_⟩
    simp only [NumDisjoint, e920]; omega
  · -- the frame of the calls so far
    refine (h.sofar.then_call aft.cm (fun x hx => ⟨⟨Hm.ctx.brk, 4096, .brk, .metaArea⟩,
      List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)), (chg x).1 hx⟩)
      (fun w hw => by cases hw)
      (fun r hr x hin => ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩)).then_kept kb injz
      aft.sys.files ⟨sp, csp⟩ (fun w hw => by rw [List.mem_singleton] at hw; subst hw; exact w920) ?_
    intro w hw
    rw [List.mem_singleton] at hw; subst hw
    exact .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], within_ctx (by unfold ctxSize; omega)⟩

/-! ## Apart from the new page -/

/-- **Every field outside the context is apart from a range that misses every region and the
static fields.** -/
theorem fields_apart_of {E : HeapEnv} {H : HeapState} (hwf : HeapLayout E H) {X : ProvableZdr.Llama2c.Range}
    (hreg : ∀ r ∈ H.regions, NumDisjoint r.range X)
    (hst : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range X) {f : Field}
    (hf : f ∈ H.fieldsWithout []) : NumDisjoint f.range X := by
  unfold HeapState.fieldsWithout at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((hs | hs) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact hst f (List.mem_append_left _ hs)
  · exact hst f (List.mem_append_right _ hs)
  · unfold HeapState.areaFields at har
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 har
    obtain ⟨prov, hreg'⟩ := hwf.areaRegion A hA
    exact NumDisjoint.within (r := (A, 4096)) ⟨Nat.le_refl _, by dsimp only [Field.range]; omega⟩
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hreg _ hreg')
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    obtain ⟨r, hr, -, hw, -⟩ := hwf.struct_within hxa
    exact NumDisjoint.within (within_trans' (metaField_within (hwf.struct_low hxa) hfx) hw)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hreg r hr)
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    obtain ⟨r, hr, -, hw, -⟩ := hwf.struct_within hxa
    exact NumDisjoint.within (within_trans' (freeField_within (hwf.struct_low hxa) hfx) hw)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hreg r hr)
  all_goals
    have hz : f ∈ H.groupZoneFields := by
      unfold HeapState.groupZoneFields; simp only [List.mem_append]
      first | exact .inl (.inl ‹_›) | exact .inl (.inr ‹_›) | exact .inr ‹_›
    obtain ⟨r, hr, -, h1, h2⟩ := hwf.groupZone f hz
    exact NumDisjoint.within (show Within f.range r.range from ⟨h1, h2⟩) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (hreg r hr)

/-- The static fields have bytes. -/
theorem static_width_pos : ∀ f ∈ rodataFields ++ globalFields, 0 < f.width := by
  intro f hf
  simp only [rodataFields, globalFields, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl | rfl | rfl <;>
    first | decide | (dsimp only; omega)

/-- **What an unmapped page at block 16 misses**: every heap region, field and static field, the
foreign ranges, the context, the stack window and the thread pointer's word (all mapped). -/
theorem AtNew.pageApart {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtNew c Hm v z) {b : BitVec 64}
    (un : ∀ j < 4096, (Memory.space z).mappingAt? (b.toNat + j) = none) :
    (∀ r ∈ Hm.regions, NumDisjoint r.range (b, 4096)) ∧
    (∀ f ∈ Hm.fieldsWithout [], NumDisjoint f.range (b, 4096)) ∧
    (∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (b, 4096)) ∧
    (∀ x ∈ c.E.foreign, NumDisjoint (b, 4096) x) ∧
    NumDisjoint (b, 4096) (ctxAddr, ctxSize) ∧
    NumDisjoint (b, 4096) (amScratchBase c, amDepth + 8) ∧ NumDisjoint (c.tp, 8) (b, 4096) := by
  have apartP : ∀ {a : BitVec 64} {n : Nat}, 0 < n →
      (∀ i < n, (Memory.space z).mappingAt? (a.toNat + i) ≠ none) → NumDisjoint (a, n) (b, 4096) :=
    fun hn ha => disjoint_of_unmapped ha un hn (by decide)
  have regA : ∀ r ∈ Hm.regions, NumDisjoint r.range (b, 4096) := by
    intro r hr
    refine apartP (h.wf.regionsPos r hr) fun i hi => ?_
    obtain ⟨mp, hmp, -⟩ := h.data.regionsAnon r hr (r.base.toNat + i) (by omega) (by omega)
    rw [hmp]; exact Option.some_ne_none _
  have stA : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (b, 4096) := by
    intro f hf
    have hfH : f ∈ Hm.fields := by
      unfold HeapState.fields
      simp only [List.mem_append] at hf ⊢
      rcases hf with h' | h' <;> simp only [h', true_or, or_true]
    exact apartP (static_width_pos f hf) (mapped_of_readable (h.mem.fields f hfH).1)
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  refine ⟨regA, fun f hf => fields_apart_of h.wf.layout regA stA hf, stA, fun x hx => ?_, ?_, ?_, ?_⟩
  · exact (apartP (h.data.foreignMapped x hx).1 (h.data.foreignMapped x hx).2).symm
  · exact (apartP (by unfold ctxSize; decide) (mapped_of_readable h.mem.ctxRW.1)).symm
  · refine (apartP (by unfold amDepth; decide) fun i hi => ?_).symm
    by_cases hi' : i < amDepth
    · exact mapped_of_readable h.win.1 i hi'
    · unfold amDepth at hi hi'
      have := mapped_of_readable h.frame.ret.1 (i - 256) (by omega)
      rwa [show c.call.rsp.toNat + (i - 256) = (amScratchBase c).toNat + i by omega] at this
  · exact apartP (by decide) (mapped_of_readable h.errno.1)

/-- **The heap with the `brk` area is well formed.** -/
theorem brkRegs_wf {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) {b : BitVec 64} (hb : b.toNat % 4096 = 0)
    (hs : 0x419000 ≤ b.toNat) (hlt : b.toNat + 4096 ≤ AddressSpace.userAddressLimit)
    (un : ∀ j < 4096, (Memory.space z).mappingAt? (b.toNat + j) = none) :
    HeapWF c.E (linkArea Hm b (brkRegs Hm b) 0 (b + 4096) (b + 4096)) := by
  have hl : b.toNat + 4096 ≤ Memory.userLimit := Nat.le_trans hlt (by decide)
  obtain ⟨regA, -, stA, foA, ctA, -, -⟩ := h.pageApart pre un
  have code := pre.code
  have e4 : (b + 4096).toNat = b.toNat + 4096 := by
    rw [BitVec.toNat_add]; change (b.toNat + 4096) % 2 ^ 64 = _; unfold Memory.userLimit at hl; omega
  refine HeapWF.linkArea h.wf h.init hb (prov := .brk) (List.mem_append_right _ (List.mem_singleton_self _))
    (fun r hr _ => List.mem_append_left _ hr) (fun r hr _ => regA r hr) (fun h0 => absurd h0 (Nat.lt_irrefl 0))
    (.inr (.inr (by rw [e4]; omega))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact List.pairwise_append.2 ⟨h.wf.regionsDisjoint, List.pairwise_singleton _ _,
      fun r hr r' hr' => by rw [List.mem_singleton] at hr'; subst hr'; exact regA r hr⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsBelowTaskSize r hr'
    · rw [List.mem_singleton] at hr'; subst hr'; exact hlt
  · intro r hr x hx
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsForeign r hr' x hx
    · rw [List.mem_singleton] at hr'; subst hr'; exact foA x hx
  · intro r hr x hx
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsCode r hr' x hx
    · rw [List.mem_singleton] at hr'; subst hr'
      have := code_bounds x (code ▸ hx); dsimp only; omega
  · intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsCtx r hr'
    · rw [List.mem_singleton] at hr'; subst hr'; exact ctA
  · intro r hr f hf
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.layout.staticApart r hr' f hf
    · rw [List.mem_singleton] at hr'; subst hr'; exact (stA f hf).symm
  · intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsPos r hr'
    · rw [List.mem_singleton] at hr'; subst hr'; show 0 < 4096; decide
  · intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsAboveZero r hr'
    · rw [List.mem_singleton] at hr'; subst hr'
      exact (Nat.le_trans (by decide : BackingStore.pageSize ≤ 0x419000) hs)

set_option maxHeartbeats 4000000 in
/-- **From block 25 after a one-page growth to block 31**: block 25 sees the new break, block 40
stores it, and the area is the old break's page. -/
theorem grow24_tail {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z zz : KernelData} (h : AtNew c Hm v z) (r12 : word v 12 = 0) (hb : Hm.ctx.brk.toNat % 4096 = 0)
    (hs : 0x419000 ≤ Hm.ctx.brk.toNat)
    (hl : Hm.ctx.brk.toNat + 4096 ≤ LinuxUser.Syscalls.Memory.Range.taskSize)
    (hcur : (Memory.space z).programBreak.current = Hm.ctx.brk.toNat)
    (aft : AfterGrow z zz (Hm.ctx.brk.toNat / 4096) 1 (Hm.ctx.brk + 4096))
    {sc : Regs} (e0 : word sc 0 = Hm.ctx.brk + 4096) (e7 : word sc 7 = Hm.ctx.brk + 4096)
    (k : ∀ i (hi : i < Reg.count), (i = 4 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) →
      sc[i] = v[i])
    (s : List (Frame KernelData)) :
    ∃ n v₂, n ≤ 30 ∧ StepsN image n (blk 25 Fn.__malloc_alloc_meta.b25 sc zz s)
        (blk 31 Fn.__malloc_alloc_meta.b31 v₂
          (memStore zz (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 4096)) s) ∧
      AtTail c Hm Hm.ctx.brk (brkRegs Hm Hm.ctx.brk) 0 (Hm.ctx.brk + 4096) v₂
        (memStore zz (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 4096)) := by
  obtain ⟨mem₅, data₅, sys₅, inj₅, errno₅, sofar₅, areaRW, bytes₅, placed₅⟩ := grow24_heap pre h hb hs hl hcur aft
  have code := pre.code
  have tsz : LinuxUser.Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
  have chg := inPage hb
  have un : ∀ j < 4096, (Memory.space z).mappingAt? (Hm.ctx.brk.toNat + j) = none :=
    fun j hj => aft.was _ ((chg _).2 ⟨by omega, by omega⟩)
  obtain ⟨regA, fldA, -, -, ctA, winA, tpA⟩ := h.pageApart pre un
  have wf' := brkRegs_wf pre h hb hs hl un
  have off : ∀ x, (Memory.space z).mappingAt? x ≠ none → Outside (Hm.ctx.brk.toNat / 4096) 1 x := by
    intro x hx; exact Classical.byContradiction fun hc => hx (aft.was x hc)
  have offR : ∀ {a : BitVec 64} {n : Nat}, Readable z a n →
      ∀ i < n, ¬ ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 (a.toNat + i) :=
    fun hr i hi hn => hn (off _ (mapped_of_readable hr i hi))
  have offCode : ∀ x ∈ c.E.code, ¬ ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x.1.toNat := by
    intro x hx hn
    have := code_bounds x (code ▸ hx)
    exact hn (by unfold Outside BackingStore.pageSize; omega)
  have outW : ∀ x, OutsideAll [] x := fun _ _ hw => by cases hw
  -- blocks 25 and 40
  obtain ⟨v₁, st25, e5₁, k₁⟩ := b25_step sc zz s
  rw [if_pos (e7.trans e0.symm)] at st25
  have w920 : Writable image.code zz (ctxAddr + BitVec.ofNat 64 920) 8 := by
    have r := ctx_rw h.mem (off := 920) (n := 8) (by unfold ctxSize; omega)
    rw [← code]; exact writable_through aft.cm r.2 (offR r.1) offCode
  obtain ⟨v₂, st40, e5₂, k₂⟩ := b40_step v₁ zz s w920
  rw [e5₁, e0] at st40
  have p25 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st25
  have p40 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st40
  have g (i : Nat) (hi : i < Reg.count) (h5 : i ≠ 5) (h19 : i ≠ 19) : v₂[i] = sc[i] :=
    (k₂ i hi h5).trans (k₁ i hi h5 h19)
  have gv (i : Nat) (hi : i < Reg.count)
      (hk : i = 4 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) : v₂[i] = v[i] :=
    (g i hi (by omega) (by omega)).trans (k i hi hk)
  -- the frame
  have fz : AmFrame c.call v₂ z := h.frame.regs (gv 4 (by decide) (by decide)) (gv 13 (by decide) (by decide))
    (gv 14 (by decide) (by decide)) (gv 15 (by decide) (by decide)) (gv 39 (by decide) (by decide))
    (gv 53 (by decide) (by decide))
  have fzz : AmFrame c.call v₂ zz :=
    ⟨fz.rsp, fz.r13, fz.r14, fz.r15, fz.ctl,
      ⟨cm_readable aft.cm h.frame.rbx.1 (offR h.frame.rbx.1), by
        rw [cm_load aft.cm h.frame.rbx.1.1 (offR h.frame.rbx.1) (fun _ _ => outW _)]; exact h.frame.rbx.2⟩,
      ⟨cm_readable aft.cm h.frame.rbp.1 (offR h.frame.rbp.1), by
        rw [cm_load aft.cm h.frame.rbp.1.1 (offR h.frame.rbp.1) (fun _ _ => outW _)]; exact h.frame.rbp.2⟩,
      ⟨cm_readable aft.cm h.frame.r12.1 (offR h.frame.r12.1), by
        rw [cm_load aft.cm h.frame.r12.1.1 (offR h.frame.r12.1) (fun _ _ => outW _)]; exact h.frame.r12.2⟩,
      ⟨cm_readable aft.cm h.frame.ret.1 (offR h.frame.ret.1), by
        rw [cm_load aft.cm h.frame.ret.1.1 (offR h.frame.ret.1) (fun _ _ => outW _)]; exact h.frame.ret.2⟩,
      h.frame.low⟩
  have kb : KeptBytes zz (memStore zz (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 4096))
      [(ctxAddr + BitVec.ofNat 64 920, 8)] := KeptBytes.store zz _ _
  have hs0 := pre.stack.1
  unfold amDepth at hs0
  have hs24 : 24 ≤ c.call.rsp.toNat := by omega
  have sa := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).1
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs0
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 := ProvableZdr.Llama2c.rsp_sub_toNat hs24
  have e920 := ctxWord_toNat (off := 920) (by unfold CtxWord ctxSize; omega)
  have fr₅ := fzz.kept kb aft.inj hs24 fun w hw => by
    rw [List.mem_singleton] at hw; subst hw
    simp only [NumDisjoint, ctxAddr_toNat, ctxSize, tb, amDepth] at sa
    refine ⟨by simp only [e920]; unfold Memory.userLimit; omega, ?_⟩
    simp only [NumDisjoint, e920, t24]; omega
  have r5 : word v₂ 5 = Hm.ctx.brk := by rw [e5₂, e5₁, e0, BitVec.add_sub_cancel]
  have r12' : word v₂ 12 = BitVec.ofNat 64 0 := by
    rw [show word v₂ 12 = word v 12 from congrArg (Value.get 64) (gv 12 (by decide) (by decide)), r12]; rfl
  refine ⟨_, v₂, ?bound, p25.trans p40, ⟨fr₅, r5, r12', mem₅, inj₅, h.wf.layout, wf', data₅, sys₅, errno₅,
    sofar₅, areaRW, ⟨.brk, List.mem_append_right _ (List.mem_singleton_self _)⟩, ctA, fldA, winA, tpA, ?tn,
    h.init, h.metas, h.slots, h.rings, h.frees, h.base, ?gout, ?gin, ?pages, h.areas, bytes₅, placed₅,RegionCoverage.of_members (fun r hr => List.mem_append_left _ (h.cover r hr))⟩⟩
  case bound =>
    show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 25).length - 0) +
      max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 40).length - 0) ≤ 30
    decide
  case tn =>
    intro hT
    have hne : Hm.areas ≠ [] := by intro e; apply hT; unfold HeapState.tail; rw [e]; rfl
    have hA := tail_mem hne
    obtain ⟨pv, hmr⟩ := h.wf.areaRegion _ hA
    obtain ⟨pc, hcr⟩ := pre.inv.1.areaRegion _ (h.areas ▸ hA)
    have hlow := h.wf.regionsLow _ hmr
    dsimp only at hlow
    have e8 : (Hm.tail + 8).toNat = Hm.tail.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold Memory.userLimit at hlow; omega)
    have w8 : Within (Hm.tail + 8, 8) (Region.range ⟨Hm.tail, 4096, pv, .metaArea⟩) :=
      ⟨by dsimp only [Region.range]; omega, by dsimp only [Region.range]; omega⟩
    obtain ⟨hrd, hwr⟩ := h.mem.rw _ hmr rfl
    have hrd8 : Readable z (Hm.tail + 8) 8 :=
      hrd.sub (by dsimp only; rw [e8]; omega) (by dsimp only; rw [e8]; omega)
    have hwr8 : Writable c.E.code z (Hm.tail + 8) 8 :=
      hwr.sub (by dsimp only; rw [e8]; omega) (by dsimp only; rw [e8]; omega)
    have wzz := writable_through aft.cm hwr8 (offR hrd8) offCode
    exact ⟨wzz.memStore _ _, fun f hf => areaNext_apart h.wf.layout hA hf,
      NumDisjoint.within w8 ⟨Nat.le_refl _, Nat.le_refl _⟩ (regA _ hmr),
      NumDisjoint.within w8 ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.wf.regionsCtx _ hmr),
      NumDisjoint.within w8 ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.apart _ (by simp) _ hmr),
      NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ w8 (h.apart _ (by simp) _ hmr).symm,
      _, hcr, ⟨by dsimp only [Region.range]; omega, by dsimp only [Region.range]; omega⟩⟩
  case gout =>
    intro g hg hk
    rcases List.mem_append.1 hg with hg' | hg'
    · exact h.groupsOut g hg' hk
    · rw [List.mem_singleton] at hg'; subst hg'; obtain ⟨o', ho⟩ := hk; cases ho
  case gin => intro g hg _; exact List.mem_append_left _ (h.cover g hg)
  case pages =>
    have := h.pages
    show ((brkRegs Hm Hm.ctx.brk).map Region.dataPages).sum + Hm.spent ≤ c.H.dataPages + 2
    unfold HeapState.dataPages at this ⊢
    rw [List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Region.dataPages]
    omega

/-! ## A call that changes no memory -/

/-- **What a call that changes no memory leaves** (a `brk` answered with the break unchanged). -/
structure AfterSame (m z' : KernelData) : Prop where
  cm : CallMem m z' (fun _ => False) []
  space : z'.currentSpace? = m.currentSpace?
  inj : AllInjective z'
  sys : HeapSys z'

/-- Timer expiries, a change of phase, no change, a change of phase. -/
theorem same_after {m k₀ y z' : KernelData} {tid : Tid} (cur : m.current = some tid) (sys : HeapSys m)
    (inj : AllInjective m) (times : TimersExpired m k₀) (ph : PhaseChanged k₀ y tid)
    (ph' : PhaseChanged y z' tid) : AfterSame m z' := by
  obtain ⟨sp, hsp, ok⟩ := sys.space
  have mem₁ := TimersExpired.memory times
  have ck₀ : k₀.current = some tid := mem₁.2.2.1.trans cur
  have mem₂ := PhaseChanged.memory ph ck₀
  have ycur : y.current = some tid := by obtain ⟨_, _, _, _, _, hh⟩ := ph; rw [hh]; exact ck₀
  have mem₃ := PhaseChanged.memory ph' ycur
  have cmA := CallMem.of_timers times ⟨sp, hsp⟩ (fun _ => False) []
  have cmB := CallMem.of_phase ph ck₀ (fun _ => False) []
  have cmD := CallMem.of_phase ph' ycur (fun _ => False) []
  have cm : CallMem m z' (fun _ => False) [] :=
    ((cmA.trans cmB).trans cmD).mono (fun x h => by simp at h) (fun x _ w hw => by simp at hw)
  have csz : z'.currentSpace? = m.currentSpace? := mem₃.1.trans (mem₂.1.trans mem₁.1)
  have bz : z'.backing = m.backing := mem₃.2.trans (mem₂.2.trans mem₁.2.1)
  have fz : z'.fileSystem = m.fileSystem := cm.files.1
  have ms : Memory.space z' = Memory.space m := by unfold Memory.space; rw [csz]
  refine ⟨cm, csz, inj.of_space ms, ⟨Musl.CallsReady.of_kernelKept sys.ready cm.kernel,
    ⟨sp, csz.trans hsp, ok⟩, allocated_of_view sys.allocated (fun x => by rw [ms]) (by rw [bz]) fz,
    fun x mp q hm hw hb => by rw [fz]; rw [ms] at hm; exact sys.files x mp q hm hw hb,
    cm.kernel.currentProcess ▸ sys.process⟩⟩

/-- The frame through a call that keeps its bytes. -/
theorem AmFrame.of_cm {c : Call} {v : Regs} {z z' : KernelData} {Chg : Nat → Prop} (h : AmFrame c v z)
    (cm : CallMem z z' Chg [])
    (hc : ∀ {a : BitVec 64} {n : Nat}, Readable z a n → ∀ i < n, ¬ Chg (a.toNat + i)) :
    AmFrame c v z' :=
  ⟨h.rsp, h.r13, h.r14, h.r15, h.ctl,
    ⟨cm_readable cm h.rbx.1 (hc h.rbx.1), by
      rw [cm_load cm h.rbx.1.1 (hc h.rbx.1) (fun _ _ _ hw => by cases hw)]; exact h.rbx.2⟩,
    ⟨cm_readable cm h.rbp.1 (hc h.rbp.1), by
      rw [cm_load cm h.rbp.1.1 (hc h.rbp.1) (fun _ _ _ hw => by cases hw)]; exact h.rbp.2⟩,
    ⟨cm_readable cm h.r12.1 (hc h.r12.1), by
      rw [cm_load cm h.r12.1.1 (hc h.r12.1) (fun _ _ _ hw => by cases hw)]; exact h.r12.2⟩,
    ⟨cm_readable cm h.ret.1 (hc h.ret.1), by
      rw [cm_load cm h.ret.1.1 (hc h.ret.1) (fun _ _ _ hw => by cases hw)]; exact h.ret.2⟩,
    h.low⟩

/-- **The state at block 16 through a call that changes no memory.** -/
theorem AtNew.same {c : HeapCall} {Hm : HeapState} {v : Regs} {z z' : KernelData} (h : AtNew c Hm v z)
    (aft : AfterSame z z') : AtNew c Hm v z' := by
  have cm := aft.cm
  have tc : ∀ {a : BitVec 64} {n : Nat}, Readable z a n → ∀ i < n, ¬ (fun _ => False) (a.toNat + i) :=
    fun _ _ _ h => h
  have nc : ∀ x ∈ c.E.code, ¬ (fun _ => False) x.1.toNat := fun _ _ h => h
  have outW : ∀ x, OutsideAll [] x := fun _ _ hw => by cases hw
  have ms : Memory.space z' = Memory.space z := by unfold Memory.space; rw [aft.space]
  have fz : z'.fileSystem = z.fileSystem := cm.files.1
  refine ⟨h.frame.of_cm cm tc, h.wf, ⟨fun f hf => cm_holds cm (h.mem.fields f hf) (fun _ _ h => h)
      (fun _ _ => outW _), fun r hr hrw => ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, aft.sys, aft.inj, ?_, ?_, ?_,
    h.apart, h.cover, h.init, h.avail, h.rbx, h.metas, h.slots, h.rings, h.frees, h.base, h.groupsOut,
    h.pages, h.areas, h.resOld, h.bytes.trans (fun w hw i hi => by
      have low := (h.readProtected hw).1
      have offset := toNat_add_ofNat low hi
      exact cm.bytes _ (by omega) (fun e => e) (outW _)), h.placement⟩
  · obtain ⟨hrd, hwr⟩ := h.mem.rw r hr hrw
    exact ⟨cm_readable cm hrd (tc hrd), writable_through cm hwr (tc hrd) nc⟩
  · obtain ⟨hrd, hwr⟩ := h.mem.ctxRW
    exact ⟨cm_readable cm hrd (tc hrd), writable_through cm hwr (tc hrd) nc⟩
  · rw [ms]; exact h.data.budget
  · intro r hr x h1 h2 q o hq; rw [fz]; rw [ms] at hq; exact h.data.noFile r hr x h1 h2 q o hq
  · intro r hr x h1 h2; rw [ms]; exact h.data.regionsAnon r hr x h1 h2
  · unfold RangesMapped; rw [ms]; exact h.data.foreignMapped
  · intro sp hs; exact h.data.brk sp (aft.space.symm.trans hs)
  · exact ⟨cm_readable cm h.errno.1 (tc h.errno.1), by
      rw [cm_load cm h.errno.1.1 (tc h.errno.1) (fun _ _ => outW _)]; exact h.errno.2.1,
      cm_readable cm h.errno.2.2.1 (tc h.errno.2.2.1), writable_through cm h.errno.2.2.2 (tc h.errno.2.2.1) nc⟩
  · exact h.sofar.then_call cm (fun x hx => hx.elim) (fun w hw => by cases hw)
      (fun r hr x hin => ⟨r, List.mem_append_right _ hr, hin⟩)
  · exact ⟨cm_readable cm h.win.1 (tc h.win.1), writable_through cm h.win.2 (tc h.win.1) nc⟩

/-- A new `ctx.brk` keeps well-formedness when it is 0, -1 or page-aligned. -/
theorem _root_.ProvableZdr.Mallocng.HeapWF.setBrk {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H) (val : BitVec 64)
    (ok : val = 0 ∨ val = BitVec.allOnes 64 ∨ val.toNat % 4096 = 0) :
    HeapWF E { H with ctx := { H.ctx with brk := val } } :=
  hwf.withCtx _ hwf.init hwf.empty (fun a ha => hwf.issued a ha) hwf.availCount hwf.availMeta hwf.reserve
    hwf.reserveAligned ok

/-- **Block 26's store of `ctx.brk = -1`** keeps the state at block 16. -/
theorem AtNew.setFail {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) :
    AtNew c { Hm with ctx := { Hm.ctx with brk := BitVec.allOnes 64 } } v
      (memStore z (ctxAddr + BitVec.ofNat 64 920) (BitVec.allOnes 64)) := by
  have kb : KeptBytes z (memStore z (ctxAddr + BitVec.ofNat 64 920) (BitVec.allOnes 64))
      [(ctxAddr + BitVec.ofNat 64 920, 8)] := KeptBytes.store z _ _
  have hs0 := pre.stack.1
  unfold amDepth at hs0
  have hs24 : 24 ≤ c.call.rsp.toNat := by omega
  have sa := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).1
  have ta := (pre.scratchApart (c.tp, 8) (by simp)).1
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs0
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 := ProvableZdr.Llama2c.rsp_sub_toNat hs24
  have e920 := ctxWord_toNat (off := 920) (by unfold CtxWord ctxSize; omega)
  simp only [NumDisjoint, ctxAddr_toNat, ctxSize, tb, amDepth] at sa ta
  have w920 : Writable c.E.code z (ctxAddr + BitVec.ofNat 64 920) 8 :=
    (ctx_rw h.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).2
  refine ⟨h.frame.kept kb h.inj hs24 fun w hw => ?_, h.wf.setBrk _ (.inr (.inl rfl)),
    HeapMem.setBrk h.wf.layout h.mem h.inj _, ?_, HeapSys.of_kept h.sys kb, h.inj.of_space kb.space,
    h.errno.of_kept kb h.inj fun w hw => ?_, ?_, ⟨h.win.1.memStore _ _, h.win.2.memStore _ _⟩,
    h.apart, h.cover, h.init, h.avail, h.rbx, h.metas, h.slots, h.rings, h.frees, h.base, h.groupsOut,
    h.pages, h.areas, h.resOld, h.bytes.trans (breakBytes pre.inv.1 h.inj kb), h.placement⟩
  · rw [List.mem_singleton] at hw; subst hw
    refine ⟨by simp only [e920]; unfold Memory.userLimit; omega, ?_⟩
    simp only [NumDisjoint, e920, t24]; omega
  · have d := h.data.of_kept kb
    exact ⟨d.budget, d.noFile, d.regionsAnon, d.foreignMapped, fun sp hs =>
      ⟨(d.brk sp hs).1, (d.brk sp hs).2.1, (d.brk sp hs).2.2.1, (d.brk sp hs).2.2.2.1,
        fun _ h1 => absurd rfl h1⟩⟩
  · rw [List.mem_singleton] at hw; subst hw
    refine ⟨by simp only [e920]; unfold Memory.userLimit; omega, ?_⟩
    simp only [NumDisjoint, e920]; omega
  · obtain ⟨spz, cspz, -⟩ := h.sys.space
    have fr := h.sofar.then_kept kb h.inj h.sys.files ⟨spz, cspz⟩
      (fun w hw => by rw [List.mem_singleton] at hw; subst hw; exact w920) fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        exact .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], within_ctx (by unfold ctxSize; omega)⟩
    exact ⟨fr.mappings, fr.bytes, fr.files, fr.kernel⟩

/-! ## `RLIMIT_DATA` headroom -/

theorem foldl_filter_le (l : List (Nat × AddressSpace.Region)) (Q : AddressSpace.Region → Bool) (a : Nat) :
    l.foldl (fun n e => if (e.2.permissions.write = true ∧ e.2.growsDown = false) ∧ Q e.2 = false then
      n + e.2.pageCount else n) a ≤ a + ProvableZdr.Llama2c.Basic.Space.Budget.lsum l := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons, ProvableZdr.Llama2c.Basic.Space.Budget.lsum_cons]
    refine Nat.le_trans (ih _) ?_
    unfold ProvableZdr.Llama2c.Basic.Space.Budget.dp
    by_cases h1 : (e.2.permissions.write = true ∧ e.2.growsDown = false) ∧ Q e.2 = false
    · rw [if_pos h1, if_pos h1.1]; omega
    · rw [if_neg h1]; split <;> omega

/-- **`DataHeadroom` from the space's data pages.** -/
theorem headroom_of_wp {sp : AddressSpace} {limits : ResourceLimits} {pages : Nat}
    (h : ∀ limit, limits[RLIMIT_DATA]? = some limit →
      spaceDataPages sp + pages ≤ limit.soft.toNat / BackingStore.pageSize) :
    ProvableZdr.Llama2c.Basic.Space.DataHeadroom sp limits pages := by
  intro limit hl Q hlt
  have b := h limit hl
  have w : ProvableZdr.Llama2c.Basic.Space.Budget.wp sp = ProvableZdr.Llama2c.Basic.Space.Budget.lsum sp.regions.toList :=
    ProvableZdr.Llama2c.Basic.Space.Budget.wp_eq sp
  have f := foldl_filter_le sp.regions.toList Q 0
  rw [Std.TreeMap.foldl_eq_foldl_toList] at hlt
  change ProvableZdr.Llama2c.Basic.Space.Budget.wp sp + pages ≤ _ at b
  simp only [Nat.zero_add] at f
  omega

/-- The state at block 16 under registers that agree at RBX, RSP, R13–R15 and the controls. -/
theorem AtNew.regs {c : HeapCall} {Hm : HeapState} {v v' : Regs} {z : KernelData} (h : AtNew c Hm v z)
    (e3 : v'[3] = v[3]) (e4 : v'[4] = v[4]) (e13 : v'[13] = v[13]) (e14 : v'[14] = v[14])
    (e15 : v'[15] = v[15]) (e39 : v'[39] = v[39]) (e53 : v'[53] = v[53]) : AtNew c Hm v' z :=
  { h with frame := h.frame.regs e4 e13 e14 e15 e39 e53, rbx := (congrArg (Value.get 64) e3).trans h.rbx }

/-- **`RLIMIT_DATA` headroom at block 16** for up to two pages (`AmPre.room`). -/
theorem AtNew.headroom {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) {sp : AddressSpace} (hsp : z.currentSpace? = some sp)
    {pages : Nat} (hp : pages ≤ 2) :
    ∀ proc, z.currentProcess? = some proc → ProvableZdr.Llama2c.Basic.Space.DataHeadroom sp proc.limits pages := by
  intro proc hproc
  refine headroom_of_wp fun limit hl => ?_
  have room := pre.room proc limit (by rw [← h.sofar.kernel.currentProcess]; exact hproc) hl
  have b := h.data.budget
  have ms : Memory.space z = sp := by simp only [Memory.space, hsp, Option.getD_some]
  rw [ms] at b
  have := h.pages
  have := h.base
  omega

set_option maxHeartbeats 4000000 in
/-- **The `brk(ctx.brk + 4096)` path through the call game**, from block 23: a growth makes the
area at the old break and returns (`grow24_tail`, `area_tail`); an unchanged break stores
`ctx.brk = -1` and goes on to block 27 (`h27`, path vi). -/
theorem seg_brk24 {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) (df : v[22] = c.call.args[22]) (r12 : word v 12 = 0) (cnt0 : Hm.ctx.availMetaAreaCount = 0)
    (e0 : word v 0 = Hm.ctx.brk) (ne0 : Hm.ctx.brk ≠ 0) (ne1 : Hm.ctx.brk ≠ BitVec.allOnes 64)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)}
    (cur : z.current = some tid) (alone : TaskAlone z tid) {rs : List (KernelState × Decision)}
    (hrs : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) {B : Nat}
    (h27 : ∀ Hm' v' z' rs', AtNew c Hm' v' z' → Hm'.ctx.availMetaAreaCount = 0 → word v' 12 = 0 →
      Hm'.ctx.brk = BitVec.allOnes 64 → z'.current = some tid → TaskAlone z' tid →
      (∀ r ∈ rs', SiteReply c.E c.call.mem.current r) → v'[22] = c.call.args[22] →
      CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) B (acc ++ callsObserved obs rs')
        (blk 27 Fn.__malloc_alloc_meta.b27 v' z' s)) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) (30 + (max 80 (30 + B) + 2))
      (acc ++ callsObserved obs rs) (blk 23 Fn.__malloc_alloc_meta.b23 v z s) := by
  have code := pre.code
  have tsz : LinuxUser.Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
  obtain ⟨sp, hsp, ok⟩ := h.sys.space
  have ms : Memory.space z = sp := by simp only [Memory.space, hsp, Option.getD_some]
  have hz := h.data.brk sp hsp
  have hcur : sp.programBreak.current = Hm.ctx.brk.toNat := hz.2.2.2.2 ne0 ne1
  have hbk : Hm.ctx.brk.toNat % 4096 = 0 := by
    rcases h.wf.brkOk with e | e | e
    · exact absurd e ne0
    · exact absurd e ne1
    · exact e
  have lt63 : Hm.ctx.brk.toNat < 2 ^ 63 := by rw [← hcur]; exact hz.2.2.1
  have hs : 0x419000 ≤ Hm.ctx.brk.toNat := by have := hz.1; have := hz.2.1; omega
  have e4 : (Hm.ctx.brk + 4096).toNat = Hm.ctx.brk.toNat + 4096 := by
    rw [BitVec.toNat_add]; change (Hm.ctx.brk.toNat + 4096) % 2 ^ 64 = _; omega
  -- block 23
  obtain ⟨v₃, st23, a0, a7, k₃⟩ := b23_step v z s
  have p23 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st23
  have loc23 : ExpiryLocalImage image →
      ExpiryLocal image.code (blk 23 Fn.__malloc_alloc_meta.b23 v z s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 23 _ func_am rfl
  refine (CallsInvariant.steps (b := max 80 (30 + B) + 2) loc23 p23 ?_).mono (by
    show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 23).length - 0) +
      (max 80 (30 + B) + 2) ≤ 30 + (max 80 (30 + B) + 2)
    have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 23).length - 0) ≤ 30 := by
      decide
    omega)
  apply CallsInvariant.inlineSyscall site24
    (fun raw => ∀ i (hi : i < Reg.count), Live (Fn.__malloc_alloc_meta.live 24) i → raw[i] = v₃[i])
  · intro k _
    obtain ⟨raw, step, live⟩ := b24_kernel v₃ k s
    exact ⟨raw, live, step⟩
  intro raw hraw y regs k₀ atCall
  have rr (i : Nat) (hi : i < Reg.count) (hl : Live (Fn.__malloc_alloc_meta.live 24) i) : regs[i] = v₃[i] :=
    (atCall.live i hi hl).trans (hraw i hi hl)
  have hnum : callNumber regs = LinuxUser.Syscalls.Memory.Brk.number := by
    unfold callNumber
    rw [rr 0 (by decide) (by decide)]
    change word v₃ 0 &&& 0xffffffff = _
    rw [a0]; rfl
  have harg : (callArguments regs).arg1 = Hm.ctx.brk + 4096 := by
    show regs[7].get 64 = _
    rw [rr 7 (by decide) (by decide)]
    change word v₃ 7 = _
    rw [a7, e0]
  obtain ⟨ycur, yspace, -, -, -⟩ := ProvableZdr.Llama2c.Musl.Mman.callFacts atCall.ready atCall.phase cur h.sys.ready
  refine brk_reply (cont := 25) (body := Fn.__malloc_alloc_meta.b25 place___malloc_alloc_meta) rfl
    (Image.blockAddr_of_entry entry_am 25) cur h.sys.ready hsp ok h.sys.allocated h.sys.process hz.2.2.1 ?cases
    atCall hnum harg ?tail
  case cases =>
    rw [hcur, e4]
    by_cases hle : Hm.ctx.brk.toNat + 4096 ≤ LinuxUser.Syscalls.Memory.Range.taskSize
    · have e1 : BackingStore.pageCount (Hm.ctx.brk.toNat + 4096) - BackingStore.pageCount Hm.ctx.brk.toNat = 1 := by
        unfold BackingStore.pageCount BackingStore.pageSize; omega
      refine .inl ⟨by rw [← hcur]; exact hz.2.1, by omega, hle, by
        unfold BackingStore.pageCount BackingStore.pageSize; omega, ?_⟩
      rw [e1]
      exact h.headroom pre hsp (by decide)
    · exact .inr (.inr (.inr (by omega)))
  case tail =>
    intro answers value k' scope zz hR regsRet ph' shape
    have obsEq : acc ++ callsObserved obs rs ++ obs y.machine (.reply answers) =
        acc ++ callsObserved obs (rs ++ [(y.machine, .reply answers)]) := by
      simp [callsObserved, List.flatMap_append]
    rw [obsEq]
    have hrs' : ∀ r ∈ rs ++ [(y.machine, .reply answers)], SiteReply c.E c.call.mem.current r := by
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact hrs r hr
      · rw [List.mem_singleton] at hr; subst hr; exact ⟨h.sofar.kernel.current ▸ shape,
        destructiveReply_of_made (hnum ▸ atCall.pending.madeCall) (.other (by decide) (by decide))⟩
    -- the registers at block 25
    have sv (i : Nat) (hi : i < Reg.count) (hl : Live (Fn.__malloc_alloc_meta.live 24) i) (n0 : i ≠ 0)
        (n1 : i ≠ 1) (n11 : i ≠ 11) (n7 : i ≠ 7) : scope[i] = v[i] :=
      ((regsRet.2 i hi n0 n1 n11).trans (rr i hi hl)).trans (k₃ i hi n0 n7)
    have scopeDF : scope[22] = c.call.args[22] := (show scope[22] = v[22] by apply sv <;> decide).trans df
    have s0 : word scope 0 = value := congrArg (Value.get 64) regsRet.1
    have s7 : word scope 7 = Hm.ctx.brk + 4096 := by
      rw [show word scope 7 = word v₃ 7 from congrArg (Value.get 64)
        ((regsRet.2 7 (by decide) (by decide) (by decide) (by decide)).trans (rr 7 (by decide) (by decide))), a7, e0]
    obtain ⟨task, sp', ht, hs', hcase⟩ := id hR
    rw [yspace, hsp] at hs'
    cases hs'
    by_cases hv : value = Hm.ctx.brk + 4096
    · -- a growth: the area at the old break
      have hle : Hm.ctx.brk.toNat + 4096 ≤ LinuxUser.Syscalls.Memory.Range.taskSize := by
        rcases hcase with ⟨e1, -⟩ | ⟨-, -, -, -, hle⟩
        · exfalso
          have := congrArg BitVec.toNat (hv.symm.trans e1)
          rw [e4, hcur, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          omega
        · rw [e4] at hle; exact hle
      have aft0 := grow_after cur h.sys h.inj atCall.ready atCall.phase hR ph' hv
        (by rw [ms, hcur, e4]; omega) (by rw [ms]; omega)
      rw [ms, hcur, e4] at aft0
      have pc1 : BackingStore.pageCount Hm.ctx.brk.toNat = Hm.ctx.brk.toNat / 4096 := by
        unfold BackingStore.pageCount BackingStore.pageSize; omega
      have pc2 : BackingStore.pageCount (Hm.ctx.brk.toNat + 4096) - Hm.ctx.brk.toNat / 4096 = 1 := by
        unfold BackingStore.pageCount BackingStore.pageSize; omega
      rw [pc1, pc2] at aft0
      obtain ⟨n, v₂, hn, p, att⟩ := grow24_tail pre h r12 hbk hs hle (by rw [ms]; exact hcur) aft0
        (s0.trans hv) s7 (fun i hi hk => by
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact sv _ hi (by decide) (by decide) (by decide) (by decide) (by decide)) []
      obtain ⟨of, ex, post⟩ := area_tail pre att
      have ex' : ExecWithin image 80 (blk 25 Fn.__malloc_alloc_meta.b25 scope zz.machine.external []) of :=
        (ProvableZdr.Llama2c.StepsLe.exec ⟨n, hn, p⟩ ex).mono (by omega)
      exact (ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := amSiteSpec) (c := c) (s := s) (acc := acc)
        (rs := rs ++ [(y.machine, .reply answers)]) (L := L) (tid := tid) (obs := obs)
        (t := blk 25 Fn.__malloc_alloc_meta.b25 scope zz.machine.external []) ex' rfl
        (fun loc => loc "__malloc_alloc_meta" _ 25 _ func_am rfl) ⟨hrs', _, post,
        (congrArg (Value.get 1) ((returnFlag (b := 25) (body := Fn.__malloc_alloc_meta.b25) rfl ex').trans scopeDF)).trans pre.df⟩
        (amPost_kept c _)).mono (Nat.le_max_left _ _)
    · -- the break unchanged: `ctx.brk = -1`, on to block 27
      obtain ⟨-, hk'⟩ := hcase.resolve_right (fun ⟨e1, _⟩ => hv e1)
      subst hk'
      have aft := same_after cur h.sys h.inj atCall.ready atCall.phase ph'
      have h' := h.same aft
      obtain ⟨v₅, st25, -, k₅⟩ := b25_step scope zz.machine.external s
      rw [if_neg (by rw [s7, s0]; exact fun e => hv e.symm)] at st25
      have r40 := (ctx_rw h'.mem (off := 40) (n := 8) (by unfold ctxSize; omega)).1
      have w920 := (ctx_rw h'.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).2
      obtain ⟨v₆, st26, e12₆, k₆⟩ := b26_step v₅ zz.machine.external s r40 (by rw [← code]; exact w920)
      have l40 : memLoad zz.machine.external (ctxAddr + BitVec.ofNat 64 40) 64 =
          BitVec.ofNat 64 Hm.ctx.availMetaAreaCount := ctx_load h'.mem (by simp [HeapState.ctxFields])
      rw [l40, cnt0, if_pos (show BitVec.ofNat 64 0 = (0 : BitVec 64) from rfl)] at st26
      have p25 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st25
      have p26 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st26
      have loc25 : ExpiryLocalImage image →
          ExpiryLocal image.code (blk 25 Fn.__malloc_alloc_meta.b25 scope zz.machine.external s).cursor.body :=
        fun loc => loc "__malloc_alloc_meta" _ 25 _ func_am rfl
      refine (CallsInvariant.steps (b := B) loc25 (p25.trans p26) ?_).mono (Nat.le_trans (by
        show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 25).length - 0) +
          max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 26).length - 0) + B ≤ 30 + B
        have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 25).length - 0) +
          max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 26).length - 0) ≤ 30 := by decide
        omega) (Nat.le_max_right 80 (30 + B)))
      have gv (i : Nat) (hi : i < Reg.count)
          (hk : i = 3 ∨ i = 4 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) : v₆[i] = v[i] := by
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ((k₆ _ hi (by decide) (by decide)).trans (k₅ _ hi (by decide) (by decide))).trans
            (sv _ hi (by decide) (by decide) (by decide) (by decide) (by decide))
      have h6 := (h'.regs (gv 3 (by decide) (by decide)) (gv 4 (by decide) (by decide))
        (gv 13 (by decide) (by decide)) (gv 14 (by decide) (by decide)) (gv 15 (by decide) (by decide))
        (gv 39 (by decide) (by decide)) (gv 53 (by decide) (by decide))).setFail pre
      have r12₆ : word v₆ 12 = 0 := by rw [e12₆, l40, cnt0]; rfl
      obtain ⟨bb, hbb⟩ := (KeptBytes.store zz.machine.external (ctxAddr + BitVec.ofNat 64 920)
        (BitVec.allOnes 64)).eq
      have czz : zz.machine.external.current = some tid := aft.cm.kernel.current.trans cur
      have azz : TaskAlone zz.machine.external tid := aft.cm.kernel.taskAlone alone
      exact h27 _ _ _ _ h6 cnt0 r12₆ rfl (by rw [hbb]; exact czz) (by rw [hbb]; exact azz.of_tasks rfl) hrs'
        ((pathFlag (b := 25) (body := Fn.__malloc_alloc_meta.b25) rfl (p25.trans p26)).trans scopeDF)

end ProvableZdr.Mallocng.AM
