import ProvableZdr.Mallocng.AllocMeta.PathArea
import ProvableZdr.Mallocng.AllocMeta.Protect

/-!
# `alloc_meta`'s reserve path: block 18, `__mprotect`

At block 18 the next area `p` is the first page of the reserve (`AtRes`). `alloc_meta` calls
`__mprotect(p, 4096, PROT_READ|PROT_WRITE)` (`mprotect_pre`: the wrapper's precondition from the
heap's facts). What the call leaves (`mprotect_after`): the heap's memory facts at the reply's
store, the reserve page's mappings kept but for its permissions (read-write for a zero result),
and at most one more data page.
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes)
open ProvableZdr.Llama2c.Musl.Mman (MprotectPre mprotectArgs mprotectDepth MprotectKept)
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory

/-! ## The image's code -/

private theorem mem_codeRange : ∀ {l : List UInt8} {base : BitVec 64} {x : BitVec 64 × UInt8},
    x ∈ codeRange base l → ∃ i, i < l.length ∧ x.1 = base + BitVec.ofNat 64 i
  | [], _, _, h => by simp [codeRange] at h
  | b :: l, base, x, h => by
    simp only [codeRange, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, e⟩ := mem_codeRange h
      refine ⟨i + 1, by simpa using hi, ?_⟩
      rw [e, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : BitVec 64)]
      rfl

/-- **The image's code lies at `0x401000` and above, in `load1.bin`'s 69,718 bytes.** -/
theorem code_bounds : ∀ x ∈ image.code, 0x401000 ≤ x.1.toNat ∧ x.1.toNat < 0x401000 + 69718 := by
  intro x hx
  change x ∈ [load1Section].flatMap Prelude.ImageSection.toCodeMap at hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  obtain ⟨i, hi, e⟩ := mem_codeRange hx
  have hs : load1Section.bytes.toList.length = 69718 := by
    unfold Prelude.Bytes.Chunked.toList Prelude.Bytes.Chunked.toListFrom
    rw [List.length_map, List.length_range']
    rfl
  rw [hs] at hi
  rw [e]
  change 0x401000 ≤ (BitVec.ofNat 64 0x401000 + BitVec.ofNat 64 i).toNat ∧
    (BitVec.ofNat 64 0x401000 + BitVec.ofNat 64 i).toNat < 0x401000 + 69718
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem code_low : ∀ x ∈ image.code, x.1.toNat < Memory.userLimit := fun x hx => by
  have := code_bounds x hx; unfold Memory.userLimit; omega

/-! ## The state at block 18 -/

/-- **The state at block 18**: the frame; the heap `Hm` well formed, in memory and over the
address space, the kernel facts, the frame of the calls so far; the stack window, the thread
pointer's word and `errno` apart from every region; the entry's regions kept; `init_done = 1`,
no slot left, a reserve whose first page is `p` (RBP); RBX zero (the result of a failure); the
relation to the entry's heap. -/
structure AtRes (c : HeapCall) (Hm : HeapState) (v : Regs) (z : KernelData) : Prop where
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
  res : 0 < Hm.ctx.availMetaAreaCount
  r5 : word v 5 = Hm.ctx.availMetaAreas
  rbx : word v 3 = 0
  metas : Hm.metas = c.H.metas
  slots : Hm.slots = c.H.slots
  rings : Hm.rings = c.H.rings
  frees : Hm.frees = c.H.frees
  base : Hm.dataBase = c.H.dataBase
  groupsOut : ∀ g ∈ Hm.regions, (∃ o, g.kind = .group o) → g ∈ c.H.regions
  pages : Hm.dataPages ≤ c.H.dataPages
  areas : Hm.areas = c.H.areas
  /-- A reserve region other than the current reserve is the entry's. -/
  resOld : ∀ r ∈ Hm.regions, r.kind = .reserve → r ∈ c.H.regions ∨
    r = ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩
  bytes : AmBytes c.H c.call.mem z
  placement : AmPlacement c.H c.call.mem Hm.regions

/-! ## The call's arguments -/

theorem pageMask_aligned {p : BitVec 64} (h : p.toNat % 4096 = 0) :
    p &&& ProvableZdr.Llama2c.Musl.Mman.pageMask = p := by
  obtain ⟨q, hq⟩ : ∃ q, p.toNat = 4096 * q := ⟨p.toNat / 4096, by omega⟩
  have hqlt : q < 2 ^ 52 := by have := p.isLt; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (ProvableZdr.Llama2c.Musl.Mman.pageMask).toNat = 2 ^ 64 - 4096 from rfl, hq]
  have := pageMask_nat q 0 (by decide) hqlt
  simpa using this

/-- `__mprotect(p, 4096, 3)` asks `mprotect(p, 4096, 3)` for a page-aligned `p`. -/
theorem mprotectArgs_page {u : Regs} {p : BitVec 64} (h7 : word u 7 = p) (h6 : word u 6 = 4096)
    (h2 : word u 2 = 3) (al : p.toNat % 4096 = 0) (low : p.toNat + 4096 ≤ Memory.userLimit) :
    (mprotectArgs u).address = p ∧ (mprotectArgs u).length = 4096 ∧
      (mprotectArgs u).protection = 3 := by
  have hu : Memory.userLimit = 2 ^ 47 := rfl
  have pa := pageMask_aligned al
  refine ⟨by simp only [mprotectArgs, h7, pa], ?_, by simp only [mprotectArgs, h2]; rfl⟩
  simp only [mprotectArgs, h7, h6, pa]
  have e : p + 4096 + 0xfff = p + BitVec.ofNat 64 8191 := by bv_omega
  rw [e]
  have al' : (p + BitVec.ofNat 64 4096).toNat % 4096 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (p + BitVec.ofNat 64 8191) &&& ProvableZdr.Llama2c.Musl.Mman.pageMask = p + BitVec.ofNat 64 4096 := by
    obtain ⟨q, hq⟩ : ∃ q, p.toNat = 4096 * q := ⟨p.toNat / 4096, by omega⟩
    have hqlt : q + 1 < 2 ^ 52 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (ProvableZdr.Llama2c.Musl.Mman.pageMask).toNat = 2 ^ 64 - 4096 from rfl,
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hq]
    have h1 : (4096 * q + 8191 % 2 ^ 64) % 2 ^ 64 = 4096 * (q + 1) + 4095 := by omega
    have h2 : (4096 * q + 4096 % 2 ^ 64) % 2 ^ 64 = 4096 * (q + 1) := by omega
    rw [h1, h2]
    exact pageMask_nat (q + 1) 4095 (by decide) hqlt
  rw [e2]
  bv_omega

/-! ## The precondition of `__mprotect` -/

/-- The reserve's first page: aligned, in the reserve region, below the user limit, private
anonymous. -/
theorem reserve_page {c : HeapCall} {Hm : HeapState} {v : Regs} {z : KernelData}
    (h : AtRes c Hm v z) :
    Hm.ctx.availMetaAreas.toNat % 4096 = 0 ∧ Hm.ctx.availMetaAreas.toNat + 4096 ≤ Memory.userLimit ∧
      (⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩ : Region) ∈ Hm.regions ∧
      ∀ i < 4096, ∃ mp, (Memory.space z).mappingAt? (Hm.ctx.availMetaAreas.toNat + i) = some mp ∧
        (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous := by
  have hR := h.wf.reserve h.res
  have low := h.wf.regionsLow _ hR
  have res := h.res
  dsimp only at low
  have big : 4096 ≤ Hm.ctx.availMetaAreaCount * 4096 := Nat.le_mul_of_pos_left _ res
  refine ⟨h.wf.reserveAligned h.res, by omega, hR, fun i hi => ?_⟩
  exact h.data.regionsAnon _ hR _ (by dsimp only; omega) (by dsimp only; omega)

/-- The thread pointer's word, `errno` and the stack window, numerically. -/
theorem tls_nums {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) :
    c.tp.toNat + 8 ≤ Memory.userLimit ∧ (errnoAddr c.tp).toNat = c.tp.toNat + 0x34 ∧
      (errnoAddr c.tp).toNat + 4 ≤ Memory.userLimit ∧
      (c.tp.toNat + 8 ≤ c.call.rsp.toNat - 256 ∨ c.call.rsp.toNat + 8 ≤ c.tp.toNat) ∧
      ((errnoAddr c.tp).toNat + 4 ≤ c.call.rsp.toNat - 256 ∨ c.call.rsp.toNat + 8 ≤ (errnoAddr c.tp).toNat) := by
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t1 := pre.errno.1.1
  have e1 := pre.errno.2.2.2.1
  have ta := pre.tlsApart
  simp only [NumDisjoint, tb, amDepth] at ta
  have ee : (errnoAddr c.tp).toNat = c.tp.toNat + 0x34 := by
    unfold errnoAddr; rw [BitVec.toNat_add]; unfold Memory.userLimit at t1
    change (c.tp.toNat + 52) % 2 ^ 64 = _; omega
  refine ⟨t1, ee, e1, by omega, by omega⟩

/-- **`__mprotect`'s precondition at block 18.** -/
theorem mprotect_pre {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtRes c Hm v z) {u : Regs} (u2 : word u 2 = 3) (u4 : word u 4 = word v 4 - 8)
    (u6 : word u 6 = 4096) (u7 : word u 7 = word v 5) (u53 : u[53] = v[53]) :
    MprotectPre ⟨u, memStore z (word v 4 - 8) (0x406b17 : BitVec 64)⟩ u
      (memStore z (word v 4 - 8) (0x406b17 : BitVec 64)) := by
  have code := pre.code
  have hs := pre.stack.1
  unfold amDepth at hs
  obtain ⟨al, plow, hR, anon⟩ := reserve_page h
  generalize hz₀ : memStore z (word v 4 - 8) (0x406b17 : BitVec 64) = z₀
  have kb : KeptBytes z z₀ [(word v 4 - 8, 8)] := hz₀ ▸ KeptBytes.store z _ _
  have inj₀ : AllInjective z₀ := h.inj.of_space kb.space
  have rsp' : word v 4 - 8 = c.call.rsp - BitVec.ofNat 64 48 := by
    rw [h.frame.rsp]; rw [BitVec.sub_sub]; rfl
  have e48 : word u 4 = c.call.rsp - BitVec.ofNat 64 48 := u4.trans rsp'
  have e96 : word u 4 - BitVec.ofNat 64 48 = c.call.rsp - BitVec.ofNat 64 96 := by
    rw [e48, BitVec.sub_sub]; rfl
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t96 : (c.call.rsp - BitVec.ofNat 64 96).toNat = c.call.rsp.toNat - 96 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have st : amDepth ≤ c.call.rsp.toNat ∧ Readable z (amScratchBase c) amDepth ∧
      Writable c.E.code z (amScratchBase c) amDepth := ⟨pre.stack.1, h.win.1, h.win.2⟩
  have w48 := win st (k := 48) (n := 8) (by decide) (by decide)
  have w96 := win st (k := 96) (n := 48) (by decide) (by decide)
  have rlow := h.frame.ret.1.1
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  have tp53 : word u 53 = c.tp := by
    have := congrArg Prod.fst h.frame.ctl
    exact (congrArg (Value.get 64) u53).trans (this.trans pre.fs)
  have ld_tp : memLoad z₀ c.tp 64 = c.tp := by
    rw [kb.load_disj h.inj (by omega) (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      refine ⟨by rw [rsp', t48]; omega, ?_⟩
      simp only [NumDisjoint]; rw [rsp', t48]; omega)]
    exact h.errno.2.1
  have slot : Musl.errnoSlotOf u z₀ = errnoAddr c.tp := by
    unfold Musl.errnoSlotOf Musl.errnoSlot
    change memLoad z₀ (word u 53) 64 + 0x34 = _
    rw [tp53, ld_tp]; rfl
  have fr : Musl.wrapperFrame u mprotectDepth = (c.call.rsp - BitVec.ofNat 64 96, 48) := by
    unfold Musl.wrapperFrame mprotectDepth; exact Prod.ext e96 rfl
  have entry : Musl.WrapperEntry image.code u z₀ mprotectDepth := by
    obtain ⟨b, hb⟩ := kb.eq
    refine ⟨?_, code_low, ?_, ?_, ?_, fun x y _ _ ne cell => inj₀ x y trivial trivial ne cell, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb]; exact callsReady_spaces h.sys.ready z.spaces b
    · change Readable z₀ (word u 4) 8; rw [e48]; exact kb.readable w48.1
    · change (memLoad z₀ (word u 4) 64).toNat < _
      rw [u4, ← hz₀, memLoad_memStore_kernel image.code z _ (by decide) (by decide) _ (by rw [rsp', ← code]; exact w48.2)]
      decide
    · rw [fr]; exact ⟨by rw [← code]; exact kb.writable w96.2, kb.readable w96.1⟩
    · change Readable z₀ (word u 53) 8; rw [tp53]; exact kb.readable h.errno.1
    · change Apart z₀ (word u 53) 8 (Musl.wrapperFrame u mprotectDepth).1 (mprotectDepth + 8)
      rw [tp53, fr]
      exact inj₀.apart t1 (by rw [t96]; simp only [mprotectDepth]; omega)
        (by simp only [NumDisjoint, t96, mprotectDepth]; omega)
    · rw [slot, ← code]; exact kb.writable h.errno.2.2.2
    · change Apart z₀ (Musl.errnoSlotOf u z₀) 4 (Musl.wrapperFrame u mprotectDepth).1 (mprotectDepth + 8)
      rw [slot, fr]
      exact inj₀.apart e1 (by rw [t96]; simp only [mprotectDepth]; omega)
        (by simp only [NumDisjoint, t96, mprotectDepth]; omega)
    · change Apart z₀ (word u 53) 8 (Musl.errnoSlot z₀ (word u 53)) 4
      rw [show Musl.errnoSlot z₀ (word u 53) = errnoAddr c.tp from slot, tp53]
      exact inj₀.apart t1 e1 (by simp only [NumDisjoint, ee]; omega)
  have args := mprotectArgs_page (u := u) (p := Hm.ctx.availMetaAreas) (u7.trans h.r5) u6 u2 al plow
  obtain ⟨sp, hsp, ok⟩ := h.sys.space
  have hsp₀ : z₀.currentSpace? = some sp := by
    obtain ⟨b, hb⟩ := kb.eq; rw [hb]; exact hsp
  have msp : Memory.space z = sp := by simp only [Memory.space, hsp, Option.getD_some]
  have pc : Range.pageCount (mprotectArgs u).length = 1 := by rw [args.2.1]; rfl
  have cnt := h.res
  have big : 4096 ≤ Hm.ctx.availMetaAreaCount * 4096 := Nat.le_mul_of_pos_left _ cnt
  -- a byte off the reserve region is off its first page
  have off : ∀ x, ¬ (Hm.ctx.availMetaAreas.toNat ≤ x ∧
      x < Hm.ctx.availMetaAreas.toNat + Hm.ctx.availMetaAreaCount * 4096) →
      ProvableZdr.Llama2c.Basic.Space.Outside ((mprotectArgs u).address.toNat / BackingStore.pageSize)
        (Range.pageCount (mprotectArgs u).length) x := by
    intro x hx
    rw [pc, args.1]
    unfold ProvableZdr.Llama2c.Basic.Space.Outside BackingStore.pageSize
    omega
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have aw := h.apart (amScratchBase c, amDepth + 8) (by simp) _ hR
  have at' := h.apart (c.tp, 8) (by simp) _ hR
  have ae := h.apart (errnoAddr c.tp, 4) (by simp) _ hR
  simp only [NumDisjoint, Region.range, tb, amDepth] at aw at' ae
  refine ⟨⟨rfl, rfl⟩, entry, ⟨sp, hsp₀⟩, fun sp' h' => ?_, ?_, fun sp' h' => ?_, fun x hx => ?_⟩
  · rw [hsp₀] at h'; cases h'; exact ok
  · simp only [Mprotect.Arguments.permissions, LinuxUser.Syscalls.Memory.protectionPermissions, args.2.2]
    decide
  · rw [hsp₀] at h'; cases h'
    unfold Mprotect.supported
    simp only [Bool.or_eq_true]
    refine .inr ?_
    simp only [Mprotect.Arguments.grows, args.2.2, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    rw [List.all_eq_true]
    intro e he
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hin : e.1 < (mprotectArgs u).address.toNat / BackingStore.pageSize ∨
      (mprotectArgs u).address.toNat / BackingStore.pageSize + Range.pageCount (mprotectArgs u).length ≤ e.1
    · rcases hin with hin | hin
      · exact .inl (.inl (.inl (.inl hin)))
      · exact .inl (.inl (.inl (.inr hin)))
    · refine .inl (.inl (.inr ?_))
      have hg := (Std.TreeMap.mem_toList_iff_getElem?_eq_some).mp he
      rw [← Std.TreeMap.get?_eq_getElem?, LinuxUserProofs.Memory.Regions.get?_mappings] at hg
      rw [pc, args.1] at hin
      have pe : e.1 = Hm.ctx.availMetaAreas.toNat / BackingStore.pageSize := by omega
      obtain ⟨mp, hmp, -, hk⟩ := anon 0 (by decide)
      rw [msp] at hmp
      change sp.mapping? ((Hm.ctx.availMetaAreas.toNat + 0) / BackingStore.pageSize) = some mp at hmp
      rw [Nat.add_zero, ← pe, hg] at hmp
      cases hmp
      rw [hk]; rfl
  · rcases hx with ⟨b, hb, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact off _ (h.wf.regionsCode _ hR b (code ▸ hb))
    · apply off
      simp only [mprotectDepth] at h1
      rw [e96, t96] at h1
      rw [e48, t48] at h2
      omega
    · apply off
      rw [tp53] at h1 h2
      omega
    · apply off
      rw [slot, ee] at h1 h2
      rw [ee] at ae
      omega

/-! ## What `__mprotect` leaves -/

/-- Mappings that differ at most in their permissions resolve every byte alike. -/
theorem location_of_perm {sp sp' : AddressSpace} {q : AddressSpace.Permissions}
    (h : ∀ x, sp'.mappingAt? x = sp.mappingAt? x ∨
      sp'.mappingAt? x = (sp.mappingAt? x).map fun m => { m with permissions := q }) (x : Nat) :
    Memory.location sp' x = Memory.location sp x := by
  unfold Memory.location AddressSpace.resolve
  rcases h x with e | e <;> rw [e]
  cases sp.mappingAt? x with
  | none => rfl
  | some m =>
    change (m.backing.map (fun p => (_, p, x % BackingStore.pageSize))).map _ =
      (m.backing.map (fun p => (m, p, x % BackingStore.pageSize))).map _
    cases m.backing <;> rfl

/-- Writability through a change of mappings that keeps the range's mappings and every location. -/
theorem writable_of_view {code : CodeMap} {k k' : KernelData} {a : BitVec 64} {n : Nat}
    (maps : ∀ i < n, (Memory.space k').mappingAt? (a.toNat + i) = (Memory.space k).mappingAt? (a.toNat + i))
    (locs : ∀ x, Memory.location (Memory.space k') x = Memory.location (Memory.space k) x)
    (hw : Writable code k a n) : Writable code k' a n :=
  ⟨hw.1, fun i hi => by rw [maps i hi]; exact hw.2.1 i hi, fun x hx i hi j hj cell l1 l2 => by
    rw [locs] at l1 l2; exact hw.2.2 x hx i hi j hj cell l1 l2⟩

theorem sub48_add8 (x : BitVec 64) : x - BitVec.ofNat 64 48 + 8 = x - 40 := by bv_omega

/-- `Allocated` through kernel data with the same view of the backing store's pages. -/
theorem allocated_of_view {k k' : KernelData} (h : ProvableZdr.Llama2c.Basic.Space.Allocated k)
    (locs : ∀ x, Memory.location (Memory.space k') x = Memory.location (Memory.space k) x)
    (next : k'.backing.nextPage = k.backing.nextPage) (fs : k'.fileSystem = k.fileSystem) :
    ProvableZdr.Llama2c.Basic.Space.Allocated k' :=
  ⟨fun p hp => by rw [next]; rw [fs] at hp; exact h.files p hp,
    fun x p off hl => by rw [next]; rw [locs] at hl; exact h.mapped x p off hl⟩

/-- `FilesApart` through kernel data whose mappings are the old ones, or the old ones with new
permissions over pages that no file page backs. -/
theorem filesApart_of_perm {k k' : KernelData} (h : ProvableZdr.Llama2c.Basic.Space.FilesApart k) {q : AddressSpace.Permissions}
    (fs : k'.fileSystem = k.fileSystem)
    (rel : ∀ x, (Memory.space k').mappingAt? x = (Memory.space k).mappingAt? x ∨
      ((Memory.space k').mappingAt? x = ((Memory.space k).mappingAt? x).map (fun m => { m with permissions := q }) ∧
        ∀ p off, Memory.location (Memory.space k) x = some (p, off) → p ∉ k.fileSystem.pages)) :
    ProvableZdr.Llama2c.Basic.Space.FilesApart k' := by
  intro x m p hm hw hb
  rw [fs]
  rcases rel x with e | ⟨e, nf⟩
  · exact h x m p (e ▸ hm) hw hb
  · rw [e] at hm
    cases hk : (Memory.space k).mappingAt? x with
    | none => rw [hk] at hm; cases hm
    | some m₀ =>
      rw [hk] at hm
      cases hm
      apply nf p (x % BackingStore.pageSize)
      unfold Memory.location AddressSpace.resolve
      rw [hk]
      change (m₀.backing.map _).map _ = _
      rw [show m₀.backing = some p from hb]
      rfl

/-- **What `__mprotect` of the reserve page leaves**, at its output, from block 18's store `z`. -/
structure AfterProtect (c : HeapCall) (Hm : HeapState) (z : KernelData)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop where
  shape : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r
  cm : CallMem z o.store (InRange (Hm.ctx.availMetaAreas, 4096))
    [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48), (errnoAddr c.tp, 4)]
  perm : ∀ x, (Memory.space o.store).mappingAt? x = (Memory.space z).mappingAt? x ∨
    (Memory.space o.store).mappingAt? x = ((Memory.space z).mappingAt? x).map
      fun m => { m with permissions := ⟨true, true, false⟩ }
  rw : (word o.values 0).setWidth 32 = 0 → ∀ x, InRange (Hm.ctx.availMetaAreas, 4096) x →
    (Memory.space o.store).mappingAt? x = ((Memory.space z).mappingAt? x).map
      fun m => { m with permissions := ⟨true, true, false⟩ }
  fail : (word o.values 0).setWidth 32 ≠ 0 → memLoad o.store (errnoAddr c.tp) 32 ≠ 38
  space : ∃ sp, o.store.currentSpace? = some sp ∧ ProvableZdr.Llama2c.Basic.Space.RegionsOk sp ∧
    sp.programBreak = (Memory.space z).programBreak ∧
    spaceDataPages sp ≤ spaceDataPages (Memory.space z) + 1
  next : o.store.backing.nextPage = z.backing.nextPage
  files : ProvableZdr.Llama2c.Basic.Space.FilesApart o.store
  ret : o.tag = some ⟨64, (0x406b17 : BitVec 64)⟩
  regs : word o.values 4 = c.call.rsp - 40

set_option maxHeartbeats 1000000 in
/-- **`__mprotect`'s postcondition, for the heap.** -/
theorem mprotect_after {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtRes c Hm v z) {u : Regs} (u2 : word u 2 = 3)
    (u4 : word u 4 = word v 4 - 8) (u6 : word u 6 = 4096) (u7 : word u 7 = word v 5)
    (u53 : u[53] = v[53]) {o : CFG.Output Value KernelData Reg.count}
    {rs : List (KernelState × Decision)}
    (post : ProvableZdr.Llama2c.Musl.Mman.mprotectSpec.post
      ⟨u, memStore z (word v 4 - 8) (0x406b17 : BitVec 64)⟩ o rs) :
    AfterProtect c Hm z o rs := by
  have code := pre.code
  have hs := pre.stack.1
  unfold amDepth at hs
  obtain ⟨al, plow, hR, anon⟩ := reserve_page h
  obtain ⟨t, s₁, d, value, k', cur', hrs, ⟨k₀, times₀, ph₀⟩, call, ⟨raw, rawOk, outc⟩, ret, rax,
    errno, -, task, ph, W, found, inW, stored⟩ := post
  generalize hz₀ : memStore z (word v 4 - 8) (0x406b17 : BitVec 64) = z₀ at *
  change z₀.current = some t at cur'
  have kb : KeptBytes z z₀ [(word v 4 - 8, 8)] := hz₀ ▸ KeptBytes.store z _ _
  have rsp' : word v 4 - 8 = c.call.rsp - BitVec.ofNat 64 48 := by
    rw [h.frame.rsp]; rw [BitVec.sub_sub]; rfl
  have e48 : word u 4 = c.call.rsp - BitVec.ofNat 64 48 := u4.trans rsp'
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  have tp53 : word u 53 = c.tp := by
    have := congrArg Prod.fst h.frame.ctl
    exact (congrArg (Value.get 64) u53).trans (this.trans pre.fs)
  -- the space and the backing store at the call
  obtain ⟨sp, hsp, ok⟩ := h.sys.space
  have m₁ := TimersExpired.memory times₀
  have curk₀ : k₀.current = some t := m₁.2.2.1.trans cur'
  have m₂ := PhaseChanged.memory ph₀ curk₀
  have hsp₀ : z₀.currentSpace? = some sp := by obtain ⟨b, hb⟩ := kb.eq; rw [hb]; exact hsp
  have hsp₁ : s₁.external.currentSpace? = some sp := m₂.1.trans (m₁.1.trans hsp₀)
  obtain ⟨task', sp₁, choice, eff, ct, cs, he, hv, hk⟩ := outc
  rw [hsp₁] at cs; cases cs
  have found₁ : s₁.external.space? task'.space = some sp := by
    unfold KernelData.currentSpace? at hsp₁; rw [ct] at hsp₁; exact hsp₁
  -- the effect
  have args₀ := mprotectArgs_page (u := u) (p := Hm.ctx.availMetaAreas) (u7.trans h.r5) u6 u2 al plow
  have dec : Mprotect.Arguments.decode raw = mprotectArgs u := rawOk
  have args : (Mprotect.Arguments.decode raw).address = Hm.ctx.availMetaAreas ∧
      (Mprotect.Arguments.decode raw).length = 4096 ∧ (Mprotect.Arguments.decode raw).protection = 3 := by
    rw [dec]; exact args₀
  have hvalid : Mprotect.validate (Mprotect.Arguments.decode raw) = none := by
    unfold Mprotect.validate Mprotect.Arguments.grows
    rw [args.1, args.2.1, args.2.2]
    have : Hm.ctx.availMetaAreas.toNat + Range.byteLength 4096 < 2 ^ 64 := by
      have : Range.byteLength (4096 : BitVec 64) = 4096 := rfl
      unfold Memory.userLimit at plow; omega
    have al' : Hm.ctx.availMetaAreas.toNat % BackingStore.pageSize = 0 := al
    simp only [al', bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      show ((4096 : BitVec 64) == 0) = false from rfl, show ¬ (Hm.ctx.availMetaAreas.toNat +
        Range.byteLength 4096 ≥ 2 ^ 64) from by omega]
    decide
  have hl : ((Mprotect.Arguments.decode raw).length == 0) = false := by rw [args.2.1]; rfl
  have h1 : Range.pageCount (Mprotect.Arguments.decode raw).length = 1 := by rw [args.2.1]; rfl
  have perms : (Mprotect.Arguments.decode raw).permissions = ⟨true, true, false⟩ := by
    simp only [Mprotect.Arguments.permissions, protectionPermissions, args.2.2]; decide
  obtain ⟨sp'', cs'', ms'', ok'', wp'', pb'', keq, rel, out, zero, vals⟩ :=
    ProvableZdr.Llama2c.Basic.Space.mprotect_space ct found₁ ok he hvalid hl h1
  rw [perms] at rel zero
  rw [← hk] at cs'' ms'' keq
  rw [← hv] at zero vals
  have msp : Memory.space z = sp := by simp only [Memory.space, hsp, Option.getD_some]
  have locs'' : ∀ x, Memory.location (Memory.space k') x = Memory.location (Memory.space z) x := by
    rw [ms'', msp]; exact location_of_perm rel
  -- the page
  have pin : ∀ x, ¬ InRange (Hm.ctx.availMetaAreas, 4096) x →
      ProvableZdr.Llama2c.Basic.Space.Outside ((Mprotect.Arguments.decode raw).address.toNat / BackingStore.pageSize) 1 x := by
    intro x hx; rw [args.1]; unfold InRange at hx; unfold ProvableZdr.Llama2c.Basic.Space.Outside BackingStore.pageSize
    dsimp only at hx; omega
  have mapsz : ∀ x, ¬ InRange (Hm.ctx.availMetaAreas, 4096) x →
      (Memory.space k').mappingAt? x = (Memory.space z).mappingAt? x := by
    intro x hx; rw [ms'', msp]; exact out x (pin x hx)
  -- the kernel data along the call
  have curs₁ : s₁.external.current = some t := by
    obtain ⟨_, _, _, _, _, hh⟩ := ph₀; rw [hh]; exact curk₀
  have keq' : k' = { s₁.external with spaces := k'.spaces, backing := s₁.external.backing } := keq
  have curk' : k'.current = some t := by rw [keq']; exact curs₁
  have bk' : k'.backing = s₁.external.backing := by rw [keq']
  have fsk' : k'.fileSystem = s₁.external.fileSystem := by rw [keq']
  have bks₁ : s₁.external.backing = z₀.backing := m₂.2.trans m₁.2.1
  have fss₁ : s₁.external.fileSystem = z₀.fileSystem := by
    obtain ⟨_, _, _, _, _, hh⟩ := ph₀; rw [hh]; exact (CallMem.of_timers times₀ ⟨sp, hsp₀⟩ (fun _ => False) []).files.1
  have ms₁ : Memory.space s₁.external = sp := by simp only [Memory.space, hsp₁, Option.getD_some]
  have ms₀ : Memory.space z₀ = sp := by simp only [Memory.space, hsp₀, Option.getD_some]
  have st : amDepth ≤ c.call.rsp.toNat ∧ Readable z (amScratchBase c) amDepth ∧
      Writable c.E.code z (amScratchBase c) amDepth := ⟨pre.stack.1, h.win.1, h.win.2⟩
  have w48 := win st (k := 48) (n := 8) (by decide) (by decide)
  have w96 := win st (k := 96) (n := 48) (by decide) (by decide)
  have cma := CallMem.of_kept kb h.inj h.sys.files ⟨sp, hsp⟩ (fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; rw [rsp']; exact w48.2) (InRange (Hm.ctx.availMetaAreas, 4096))
  have cmb := CallMem.of_timers times₀ ⟨sp, hsp₀⟩ (InRange (Hm.ctx.availMetaAreas, 4096)) []
  have cmc := CallMem.of_phase ph₀ curk₀ (InRange (Hm.ctx.availMetaAreas, 4096)) []
  have locs₁ : ∀ x, Memory.location (Memory.space s₁.external) x = Memory.location (Memory.space z) x := by
    intro x; rw [ms₁, msp]
  have alloc₁ : ProvableZdr.Llama2c.Basic.Space.Allocated s₁.external :=
    allocated_of_view h.sys.allocated locs₁ (by rw [bks₁, kb.nextPage]) (by rw [fss₁, cma.files.1])
  have cmd : CallMem s₁.external k' (InRange (Hm.ctx.availMetaAreas, 4096)) [] := by
    refine CallMem.of_frame ⟨fun x hx => ?_, fun p _ off _ => by rw [bk'], fsk'⟩ alloc₁ ?_ []
    · rw [ms'', ms₁]; exact out x (pin x hx)
    · apply (KernelKept.refl_of_space ⟨sp, hsp₁⟩).of_memoryChange ct
        (by rw [keq'])
      · intro sid ne
        obtain ⟨n, split, _, effect, _⟩ := ProvableZdr.Llama2c.Basic.Space.mprotect_normal he hvalid hl
        rw [hk, effect]
        cases split
        · exact KernelKept.space?_modify_ne _ _ sid _ ne
        · exact (KernelKept.space?_modify_ne _ _ sid _ ne).trans
            (KernelKept.space?_modify_ne _ _ sid _ ne)
      · intro x mp mapped _
        rw [ms''] at mapped
        rw [ms₁]
        rcases rel x with same | permissions
        · exact ⟨mp, same.symm.trans mapped, rfl⟩
        · rw [permissions] at mapped
          obtain ⟨old, entry, rfl⟩ := Option.map_eq_some_iff.mp mapped
          exact ⟨old, entry, rfl⟩
  have cme := CallMem.of_setPhase curk' found ph (InRange (Hm.ctx.availMetaAreas, 4096)) []
  generalize hk'' : k'.setTask t { task with phase := ph } = k'' at stored cme
  have spk'' : Memory.space k'' = sp'' := by
    rw [← hk'', ← ms'']; unfold Memory.space
    rw [currentSpace_setTask k' t task { task with phase := ph } curk' found rfl]
  have csk'' : k''.currentSpace? = some sp'' := by
    rw [← hk'', currentSpace_setTask k' t task { task with phase := ph } curk' found rfl]; exact cs''
  have locsk'' : ∀ x, Memory.location (Memory.space k'') x = Memory.location (Memory.space z) x := by
    intro x; rw [spk'', msp]; exact location_of_perm rel x
  have injk'' : AllInjective k'' := fun x y hx hy ne cell l1 => by
    rw [locsk''] at l1 ⊢; exact h.inj x y hx hy ne cell l1
  have fsk'' : k''.fileSystem = z.fileSystem := by
    rw [← hk'']; change k'.fileSystem = _; rw [fsk', fss₁, cma.files.1]
  have filesk'' : ProvableZdr.Llama2c.Basic.Space.FilesApart k'' := by
    refine filesApart_of_perm (q := ⟨true, true, false⟩) h.sys.files fsk'' fun x => ?_
    rw [spk'', msp]
    by_cases hx : InRange (Hm.ctx.availMetaAreas, 4096) x
    · rcases rel x with e | e
      · exact .inl e
      · refine .inr ⟨e, fun q off hl => ?_⟩
        rw [← msp] at hl
        have hx2 := hx.2
        have big := Nat.le_mul_of_pos_left 4096 h.res
        dsimp only at hx2
        exact h.data.noFile _ hR x hx.1 (by dsimp only; omega) q off hl
    · exact .inl (out x (pin x hx))
  -- the wrapper's stores
  have e96 : word u 4 - BitVec.ofNat 64 48 = c.call.rsp - BitVec.ofNat 64 96 := by
    rw [e48, BitVec.sub_sub]; rfl
  have t96 : (c.call.rsp - BitVec.ofNat 64 96).toNat = c.call.rsp.toNat - 96 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have fr : Musl.wrapperFrame u mprotectDepth = (c.call.rsp - BitVec.ofNat 64 96, 48) := by
    unfold Musl.wrapperFrame mprotectDepth; exact Prod.ext e96 rfl
  have rlow₀ := h.frame.ret.1.1
  have ld_tp : memLoad z₀ c.tp 64 = c.tp := by
    rw [kb.load_disj h.inj (by omega) (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      refine ⟨by rw [rsp', t48]; omega, ?_⟩
      simp only [NumDisjoint]; rw [rsp', t48]; omega)]
    exact h.errno.2.1
  have slot : Musl.errnoSlotOf u z₀ = errnoAddr c.tp := by
    unfold Musl.errnoSlotOf Musl.errnoSlot
    change memLoad z₀ (word u 53) 64 + 0x34 = _
    rw [tp53, ld_tp]; rfl
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have big := Nat.le_mul_of_pos_left 4096 h.res
  have rlow := h.frame.ret.1.1
  have aw := h.apart (amScratchBase c, amDepth + 8) (by simp) _ hR
  have ae := h.apart (errnoAddr c.tp, 4) (by simp) _ hR
  simp only [NumDisjoint, Region.range, tb, amDepth] at aw ae
  have mapsk'' : ∀ x, ¬ InRange (Hm.ctx.availMetaAreas, 4096) x →
      (Memory.space k'').mappingAt? x = (Memory.space z).mappingAt? x := by
    intro x hx; rw [spk'', ← ms'']; exact mapsz x hx
  have wrFrame : Writable c.E.code k'' (c.call.rsp - BitVec.ofNat 64 96) 48 :=
    writable_of_view (fun i hi => mapsk'' _ (by unfold InRange; dsimp only; rw [t96]; omega)) locsk'' w96.2
  have wrErr : Writable c.E.code k'' (errnoAddr c.tp) 4 :=
    writable_of_view (fun i hi => mapsk'' _ (by unfold InRange; dsimp only; omega)) locsk'' h.errno.2.2.2
  have wrW : ∀ w ∈ W, Writable c.E.code k'' w.1 w.2 := by
    intro w hw
    obtain ⟨a, ha, h1, h2⟩ := inW w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [fr] at h1 h2; exact wrFrame.sub h1 h2
    · rw [slot] at h1 h2; exact wrErr.sub h1 h2
  have cmf := CallMem.of_stored stored injk'' filesk'' ⟨sp'', csk''⟩ wrW (InRange (Hm.ctx.availMetaAreas, 4096))
  have cm := ((((cma.trans cmb).trans cmc).trans cmd).trans cme).trans cmf
  obtain ⟨k₃, kb₃, times₃⟩ := stored
  have m₃ := TimersExpired.memory times₃
  have spo : Memory.space o.store = Memory.space k'' := by
    rw [← kb₃.space]; unfold Memory.space; rw [m₃.1]
  have cso : o.store.currentSpace? = some sp'' := by
    rw [m₃.1]; obtain ⟨b, hb⟩ := kb₃.eq; rw [hb]; exact csk''
  have pc : (word o.values 0).setWidth 32 = 0 → value = 0 := by
    intro h0
    rcases vals with e | ⟨er, -, e⟩
    · exact e
    · exfalso
      have bad := (ProvableZdr.Llama2c.Basic.Space.errno_of_result er).1
      rw [← e] at bad
      rw [rax, if_pos bad] at h0
      exact absurd h0 (by decide)
  refine ⟨?_, cm.mono (fun x hx => by simp only [or_self] at hx; exact hx) ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hrs]; intro r hr; rw [List.mem_singleton] at hr; subst hr
    obtain ⟨a, argsA, mc, ans⟩ := call
    have prot : a.arg3 = 3 := (congrArg Mprotect.Arguments.protection argsA).trans args₀.2.2
    have base : a.arg1 = Hm.ctx.availMetaAreas := (congrArg Mprotect.Arguments.address argsA).trans args₀.1
    have len : a.arg2 = 4096 := (congrArg Mprotect.Arguments.length argsA).trans args₀.2.1
    have page : HeapProtectPage s₁.external a := by
      have space : Memory.space s₁.external = Memory.space z := by rw [msp]; simp [Memory.space,hsp₁]
      refine ⟨prot,len,base ▸ al,base ▸ plow,?_,?_⟩
      · intro i hi
        rw [base,space]
        exact anon i hi
      · intro x lo hi mp q mapped backed
        rw [base] at lo
        rw [base,len] at hi
        rw [space] at mapped
        rw [fss₁,cma.files.1]
        have big := Nat.le_mul_of_pos_left 4096 h.res
        change x < Hm.ctx.availMetaAreas.toNat + 4096 at hi
        have inReserve : x < Hm.ctx.availMetaAreas.toNat + Hm.ctx.availMetaAreaCount * 4096 := by omega
        exact h.data.noFile _ hR x lo inReserve q _ (Memory.location_of_mapping _ _ _ _ mapped backed)
    have initial : z₀.current = z.current := by obtain ⟨backing, hb⟩ := kb.eq; rw [hb]
    exact ⟨⟨curs₁.trans (cur'.symm.trans (initial.trans h.sofar.kernel.current)), value, k',
      .inr (.inr (.inl ⟨a, page, mc, ans⟩))⟩, destructiveReply_of_made mc (.other (by decide) (by decide))⟩
  · intro x hx w hw hin
    simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw
    · apply hx (c.call.rsp - BitVec.ofNat 64 48, 8) (by simp); rw [← rsp']; exact hin
    · obtain ⟨a, ha, h1, h2⟩ := inW w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [fr] at h1 h2
        exact hx (c.call.rsp - BitVec.ofNat 64 96, 48) (by simp) ⟨by dsimp only at h1 ⊢; omega,
          by dsimp only at h2 ⊢; omega⟩
      · rw [slot] at h1 h2
        exact hx (errnoAddr c.tp, 4) (by simp) ⟨by dsimp only at h1 ⊢; omega,
          by dsimp only at h2 ⊢; omega⟩
  · intro x; rw [spo, spk'', msp]; exact rel x
  · intro h0 x hx; rw [spo, spk'', msp]
    refine zero (pc h0) x ?_
    rw [args.1]; unfold InRange at hx; unfold ProvableZdr.Llama2c.Basic.Space.Outside BackingStore.pageSize
    dsimp only at hx; omega
  · intro hne
    rcases vals with e | ⟨er, ne, e⟩
    · exfalso; apply hne
      rw [rax, e]; rfl
    · obtain ⟨bad, val⟩ := ProvableZdr.Llama2c.Basic.Space.errno_of_result er
      rw [← e] at bad val
      have ev := errno bad
      change memLoad o.store (Musl.errnoSlotOf u z₀) 32 = _ at ev
      rw [slot, val] at ev
      rw [ev]
      intro h38
      apply ne
      obtain ⟨n, h1, h2⟩ := er
      have : n = 38 := by
        have := congrArg BitVec.toNat h38
        simp only [BitVec.toNat_ofNat] at this
        change n % 4294967296 = 38 at this
        omega
      subst this; rfl
  · exact ⟨sp'', cso, ok'', by rw [pb'', msp], by rw [msp]; exact wp''⟩
  · rw [m₃.2.1, kb₃.nextPage, ← hk'']; change k'.backing.nextPage = _
    rw [bk', bks₁, kb.nextPage]
  · intro x m q hm hw hb
    rw [cmf.files.1]
    rw [spo] at hm
    exact filesk'' x m q hm hw hb
  · rw [ret.1]; congr 2
    change memLoad z₀ (word u 4) 64 = _
    rw [u4, ← hz₀, memLoad_memStore_kernel image.code z _ (by decide) (by decide) _ (by rw [rsp', ← code]; exact w48.2)]
  · rw [ret.2.1]; change word u 4 + 8 = _; rw [e48]; exact sub48_add8 _

/-! ## Fields and reserve regions -/

theorem within_trans' {x r s : ProvableZdr.Llama2c.Range} (h₁ : Within x r) (h₂ : Within r s) : Within x s :=
  ⟨Nat.le_trans h₂.1 h₁.1, Nat.le_trans h₁.2 h₂.2⟩

/-- **No field outside the context touches a reserve region**: every such field is static, in a
meta area or in a group mapping. -/
theorem fields_apart_reserve {E : HeapEnv} {H : HeapState} (hwf : HeapLayout E H) {R : Region}
    (hR : R ∈ H.regions) (hk : R.kind = .reserve) {f : Field} (hf : f ∈ H.fieldsWithout []) :
    NumDisjoint f.range R.range := by
  have area : ∀ {A : BitVec 64} {prov : Prov}, (⟨A, 4096, prov, .metaArea⟩ : Region) ∈ H.regions →
      NumDisjoint (A, 4096) R.range := fun hA =>
    hwf.regions_disjoint hA hR (by intro e; rw [← e] at hk; cases hk)
  unfold HeapState.fieldsWithout at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((hs | hs) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact (hwf.staticApart R hR f (List.mem_append_left _ hs)).symm
  · exact (hwf.staticApart R hR f (List.mem_append_right _ hs)).symm
  · unfold HeapState.areaFields at har
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 har
    obtain ⟨prov, hreg⟩ := hwf.areaRegion A hA
    exact NumDisjoint.within (r := (A, 4096)) ⟨Nat.le_refl _, by dsimp only [Field.range]; omega⟩
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (area hreg)
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    obtain ⟨r, hr, hkr, hw, -⟩ := hwf.struct_within hxa
    exact NumDisjoint.within (within_trans' (metaField_within (hwf.struct_low hxa) hfx) hw)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.regions_disjoint hr hR (by intro e; rw [← e] at hk; rw [hkr] at hk; cases hk))
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    obtain ⟨r, hr, hkr, hw, -⟩ := hwf.struct_within hxa
    exact NumDisjoint.within (within_trans' (freeField_within (hwf.struct_low hxa) hfx) hw)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.regions_disjoint hr hR (by intro e; rw [← e] at hk; rw [hkr] at hk; cases hk))
  all_goals
    have hz : f ∈ H.groupZoneFields := by
      unfold HeapState.groupZoneFields; simp only [List.mem_append]
      first | exact .inl (.inl ‹_›) | exact .inl (.inr ‹_›) | exact .inr ‹_›
    obtain ⟨r, hr, ⟨o, ho⟩, h1, h2⟩ := hwf.groupZone f hz
    exact NumDisjoint.within (show Within f.range r.range from ⟨h1, h2⟩) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (hwf.regions_disjoint hr hR (by intro e; rw [← e] at hk; rw [ho] at hk; cases hk))

/-- **An area's `next` word is apart from every field outside the context.** -/
theorem areaNext_apart {E : HeapEnv} {H : HeapState} (hwf : HeapLayout E H) {A : BitVec 64}
    (hA : A ∈ H.areas) {f : Field} (hf : f ∈ H.fieldsWithout []) :
    NumDisjoint f.range (A + 8, 8) := by
  obtain ⟨prov, hreg⟩ := hwf.areaRegion A hA
  have hlow := hwf.regionsLow _ hreg
  dsimp only at hlow
  have e8 : (A + 8).toNat = A.toNat + 8 :=
    toNat_add_small (c := 8) (by unfold Memory.userLimit at hlow; omega)
  have inArea : Within (A + 8, 8) (A, 4096) := ⟨by dsimp only; omega, by dsimp only; omega⟩
  have viaRegion : ∀ r ∈ H.regions, r ≠ ⟨A, 4096, prov, .metaArea⟩ → Within f.range r.range →
      NumDisjoint f.range (A + 8, 8) :=
    fun r hr hne hw => NumDisjoint.within hw inArea (hwf.regions_disjoint hr hreg hne)
  -- a struct of an area
  have viaStruct : ∀ a ∈ H.metaAddrs ++ H.freeAddrs, Within f.range (a, metaBytes) →
      NumDisjoint f.range (A + 8, 8) := by
    intro a ha hw
    obtain ⟨A', -, k, hk, -, -, -, hv, pa, hra⟩ := hwf.issued_within ha
    by_cases e : A' = A
    · subst e
      have h1 := hw.1
      simp only [NumDisjoint, e8]; dsimp only at h1 hv ⊢
      simp only [areaHeader, metaBytes] at hv; omega
    · have hne : (⟨A', 4096, pa, .metaArea⟩ : Region) ≠ ⟨A, 4096, prov, .metaArea⟩ := by
        intro h; injection h with h1; exact e h1
      simp only [areaHeader, metaBytes, areaSlots] at hv hk
      exact viaRegion _ hra hne (within_trans' hw ⟨by dsimp only [Region.range]; omega,
        by dsimp only [Region.range]; simp only [metaBytes]; omega⟩)
  unfold HeapState.fieldsWithout at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((hs | hs) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ inArea
      (hwf.staticApart _ hreg f (List.mem_append_left _ hs)).symm
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ inArea
      (hwf.staticApart _ hreg f (List.mem_append_right _ hs)).symm
  · unfold HeapState.areaFields at har
    obtain ⟨A', hA', rfl⟩ := List.mem_map.1 har
    by_cases e : A' = A
    · subst e; simp only [NumDisjoint, Field.range, e8]; omega
    · obtain ⟨pa, hra⟩ := hwf.areaRegion A' hA'
      have hne : (⟨A', 4096, pa, .metaArea⟩ : Region) ≠ ⟨A, 4096, prov, .metaArea⟩ := by
        intro h; injection h with h1; exact e h1
      exact viaRegion _ hra hne ⟨by dsimp only [Field.range, Region.range]; omega,
        by dsimp only [Field.range, Region.range]; omega⟩
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    exact viaStruct _ hxa (metaField_within (hwf.struct_low hxa) hfx)
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    exact viaStruct _ hxa (freeField_within (hwf.struct_low hxa) hfx)
  all_goals
    have hz : f ∈ H.groupZoneFields := by
      unfold HeapState.groupZoneFields; simp only [List.mem_append]
      first | exact .inl (.inl ‹_›) | exact .inl (.inr ‹_›) | exact .inr ‹_›
    obtain ⟨r, hr, ⟨o, ho⟩, h1, h2⟩ := hwf.groupZone f hz
    exact viaRegion r hr (by intro e; rw [e] at ho; cases ho) ⟨h1, h2⟩

/-! ## The regions after the reserve gave a page -/

def isReserve (r : Region) : Bool := match r.kind with | .reserve => true | _ => false

theorem isReserve_false {r : Region} (h : isReserve r = false) : r.kind ≠ .reserve := by
  intro e; unfold isReserve at h; rw [e] at h; cases h

theorem isReserve_of_ne {r : Region} (h : r.kind ≠ .reserve) : isReserve r = false := by
  unfold isReserve; cases hk : r.kind <;> first | rfl | exact absurd hk h

/-- The exact reservation named by the current context. -/
abbrev activeReserve (p : BitVec 64) (n : Nat) : Region := ⟨p,n*4096,.mmap,.reserve⟩

/-- Taking the first page replaces the active reservation with an area and its remainder.
Other reservations describe mappings untouched by this mprotect. -/
def takeRes (regions : List Region) (p : BitVec 64) (n : Nat) : List Region :=
  regions.filter (fun r => decide (r ≠ activeReserve p n)) ++
    ((⟨p, 4096, .mmap, .metaArea⟩ : Region) ::
      if 1 < n then [⟨p + 4096, (n - 1) * 4096, .mmap, .reserve⟩] else [])

theorem mem_takeRes {regions : List Region} {p : BitVec 64} {n : Nat} {r : Region} :
    r ∈ takeRes regions p n ↔ (r ∈ regions ∧ r ≠ activeReserve p n) ∨ r = ⟨p, 4096, .mmap, .metaArea⟩ ∨
      (1 < n ∧ r = ⟨p + 4096, (n - 1) * 4096, .mmap, .reserve⟩) := by
  by_cases tail : 1<n <;> simp [takeRes,tail]

theorem dataPages_filter (l : List Region) :
    ((l.filter (fun r => !isReserve r)).map Region.dataPages).sum = (l.map Region.dataPages).sum := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · simp only [List.map_cons, List.sum_cons, ih]
    · rename_i h
      have : isReserve r = true := by simpa using h
      have h0 : r.dataPages = 0 := by
        unfold isReserve at this; unfold Region.dataPages
        cases hk : r.kind <;> rw [hk] at this <;> simp_all
      rw [ih, h0, Nat.zero_add]

theorem dataPages_filter_active (l : List Region) (p : BitVec 64) (n : Nat) :
    ((l.filter (fun r => decide (r ≠ activeReserve p n))).map Region.dataPages).sum = (l.map Region.dataPages).sum := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    by_cases keep : r ≠ activeReserve p n
    · simp [keep]
      simpa using ih
    · obtain rfl := Classical.not_not.mp keep
      simp [Region.dataPages]
      simpa using ih

theorem dataPages_takeRes (l : List Region) (p : BitVec 64) (n : Nat) :
    ((takeRes l p n).map Region.dataPages).sum = (l.map Region.dataPages).sum + 1 := by
  unfold takeRes
  rw [List.map_append, List.sum_append, dataPages_filter_active, List.map_cons, List.sum_cons]
  split <;> simp [Region.dataPages]

/-- The new regions lie in the reserve region. -/
theorem takeRes_within {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H)
    (hres : 0 < H.ctx.availMetaAreaCount) {r : Region}
    (hr : r = ⟨H.ctx.availMetaAreas, 4096, .mmap, .metaArea⟩ ∨
      (1 < H.ctx.availMetaAreaCount ∧ r = ⟨H.ctx.availMetaAreas + 4096,
        (H.ctx.availMetaAreaCount - 1) * 4096, .mmap, .reserve⟩)) :
    Within r.range (H.ctx.availMetaAreas, H.ctx.availMetaAreaCount * 4096) := by
  have hR := hwf.reserve hres
  have low := hwf.regionsLow _ hR
  dsimp only at low
  have big := Nat.le_mul_of_pos_left 4096 hres
  rcases hr with rfl | ⟨hn, rfl⟩
  · exact ⟨by dsimp only [Region.range]; omega, by dsimp only [Region.range]; omega⟩
  · have e : (H.ctx.availMetaAreas + 4096).toNat = H.ctx.availMetaAreas.toNat + 4096 :=
      toNat_add_small (c := 4096) (by unfold Memory.userLimit at low; omega)
    have m : (H.ctx.availMetaAreaCount - 1) * 4096 = H.ctx.availMetaAreaCount * 4096 - 4096 := by
      rw [Nat.sub_mul, Nat.one_mul]
    exact ⟨by dsimp only [Region.range]; rw [e]; omega, by dsimp only [Region.range]; rw [e, m]; omega⟩


/-- Every byte of the old reservation either belongs to the committed first page or to the remaining reservation. -/
theorem takeRes_coverage {E H} (wf : HeapWF E H) (res : 0<H.ctx.availMetaAreaCount) :
    RegionCoverage H.regions (takeRes H.regions H.ctx.availMetaAreas H.ctx.availMetaAreaCount) := by
  intro r hr x hit
  by_cases active : r=activeReserve H.ctx.availMetaAreas H.ctx.availMetaAreaCount
  · subst r
    obtain ⟨lo,hi⟩ := hit
    dsimp only [activeReserve] at lo hi
    by_cases first : x<H.ctx.availMetaAreas.toNat+4096
    · exact ⟨_,mem_takeRes.mpr (.inr (.inl rfl)),lo,first⟩
    · have count : 1<H.ctx.availMetaAreaCount := by omega
      have low := wf.regionsLow _ hr
      have next : (H.ctx.availMetaAreas+4096).toNat=H.ctx.availMetaAreas.toNat+4096 := toNat_add_small (a:=H.ctx.availMetaAreas) (c:=4096) (by
        dsimp only [activeReserve] at low; unfold Memory.userLimit at low; omega)
      refine ⟨_,mem_takeRes.mpr (.inr (.inr ⟨count,rfl⟩)),?_⟩
      dsimp only
      rw [next,Nat.sub_mul,Nat.one_mul]
      omega
  · exact ⟨r,mem_takeRes.mpr (.inl ⟨hr,active⟩),hit⟩

set_option maxHeartbeats 1000000 in
/-- **The linked heap after the reserve gave its first page is well formed.** -/
theorem takeRes_wf {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H) (h1 : H.ctx.initDone = 1)
    (hres : 0 < H.ctx.availMetaAreaCount) :
    HeapWF E (linkArea H H.ctx.availMetaAreas (takeRes H.regions H.ctx.availMetaAreas
      H.ctx.availMetaAreaCount) (H.ctx.availMetaAreaCount - 1) (H.ctx.availMetaAreas + 4096) H.ctx.brk) := by
  have hR := hwf.reserve hres
  have al := hwf.reserveAligned hres
  have low := hwf.regionsLow _ hR
  dsimp only at low
  have big := Nat.le_mul_of_pos_left 4096 hres
  -- every kept region is apart from the reserve
  have apartR : ∀ r ∈ H.regions, r.kind ≠ .reserve →
      NumDisjoint r.range (H.ctx.availMetaAreas, H.ctx.availMetaAreaCount * 4096) := fun r hr hk =>
    hwf.layout.regions_disjoint hr hR (by intro e; rw [e] at hk; exact hk rfl)
  have new : ∀ r : Region, (r = ⟨H.ctx.availMetaAreas, 4096, .mmap, .metaArea⟩ ∨
      (1 < H.ctx.availMetaAreaCount ∧ r = ⟨H.ctx.availMetaAreas + 4096,
        (H.ctx.availMetaAreaCount - 1) * 4096, .mmap, .reserve⟩)) →
      Within r.range (H.ctx.availMetaAreas, H.ctx.availMetaAreaCount * 4096) :=
    fun r hr => takeRes_within hwf hres hr
  have wR : Within (Region.range ⟨H.ctx.availMetaAreas, H.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩)
      (H.ctx.availMetaAreas, H.ctx.availMetaAreaCount * 4096) := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have cases' : ∀ r ∈ takeRes H.regions H.ctx.availMetaAreas H.ctx.availMetaAreaCount,
      ∃ s ∈ H.regions, Within r.range s.range := by
    intro r hr
    rcases mem_takeRes.1 hr with ⟨hr', -⟩ | e | e
    · exact ⟨r, hr', Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, hR, new r (.inl e)⟩
    · exact ⟨_, hR, new r (.inr e)⟩
  have e4 : (H.ctx.availMetaAreas + 4096).toNat = H.ctx.availMetaAreas.toNat + 4096 :=
    toNat_add_small (c := 4096) (by unfold Memory.userLimit at low; omega)
  refine HeapWF.linkArea hwf h1 al (prov := .mmap) (mem_takeRes.2 (.inr (.inl rfl)))
    (fun r hr hk => mem_takeRes.2 (.inl ⟨hr, fun eq => hk (congrArg Region.kind eq)⟩))
    (fun r hr hk => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (new _ (.inl rfl)) (apartR r hr hk))
    (fun hn => ⟨mem_takeRes.2 (.inr (.inr ⟨by omega, rfl⟩)), by rw [e4]; omega⟩) hwf.brkOk ?_
    (fun r hr => ?_) (fun r hr x hx => ?_) (fun r hr b hb => ?_) (fun r hr => ?_) (fun r hr f hf => ?_)
    (fun r hr => ?_) (fun r hr => ?_)
  · -- disjointness
    unfold takeRes
    rw [List.pairwise_append]
    refine ⟨hwf.regionsDisjoint.sublist List.filter_sublist, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, by split <;> simp⟩
      split at hb
      · rw [List.mem_singleton] at hb; subst hb
        simp only [NumDisjoint, Region.range, e4]; omega
      · cases hb
    · intro a ha b hb
      have ha' := List.mem_filter.1 ha
      have hk : a ≠ activeReserve H.ctx.availMetaAreas H.ctx.availMetaAreaCount := by simpa using ha'.2
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        (new b (by
          rcases List.mem_cons.1 hb with e | hb
          · exact .inl e
          · split at hb
            · rename_i hn; exact .inr ⟨hn, List.mem_singleton.1 hb⟩
            · cases hb))
        (hwf.layout.regions_disjoint ha'.1 hR hk)
  · obtain ⟨s', hs, hw⟩ := cases' r hr
    exact Nat.le_trans hw.2 (hwf.regionsBelowTaskSize s' hs)
  · obtain ⟨s', hs, hw⟩ := cases' r hr
    exact NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.regionsForeign s' hs x hx)
  · obtain ⟨s', hs, hw⟩ := cases' r hr
    have := hwf.regionsCode s' hs b hb
    have h1 := hw.1; have h2 := hw.2
    simp only [Region.range] at h1 h2
    omega
  · obtain ⟨s', hs, hw⟩ := cases' r hr
    exact NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.regionsCtx s' hs)
  · obtain ⟨s', hs, hw⟩ := cases' r hr
    exact NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.staticApart s' hs f hf)
  · rcases mem_takeRes.1 hr with ⟨hr', -⟩ | rfl | ⟨hn, rfl⟩
    · exact hwf.regionsPos r hr'
    · show 0 < 4096; decide
    · show 0 < (H.ctx.availMetaAreaCount - 1) * 4096; have : 0 < H.ctx.availMetaAreaCount - 1 := by omega
      exact Nat.mul_pos this (by decide)
  · obtain ⟨old, hold, within⟩ := cases' r hr
    exact Nat.le_trans (hwf.regionsAboveZero old hold) within.1

/-! ## Memory facts through a call -/

section Through

variable {z z' : KernelData} {Chg : Nat → Prop} {W : List ProvableZdr.Llama2c.Range}

theorem cm_readable (cm : CallMem z z' Chg W) {a : BitVec 64} {n : Nat} (hr : Readable z a n)
    (hc : ∀ i < n, ¬ Chg (a.toNat + i)) : Readable z' a n :=
  ⟨hr.1, fun i hi => by rw [cm.maps _ (hc i hi)]; exact hr.2 i hi⟩

theorem cm_load (cm : CallMem z z' Chg W) {a : BitVec 64} {n : Nat}
    (low : a.toNat + n / 8 ≤ Memory.userLimit) (hc : ∀ i < n / 8, ¬ Chg (a.toNat + i))
    (hw : ∀ i < n / 8, OutsideAll W (a.toNat + i)) : memLoad z' a n = memLoad z a n := by
  apply memLoad_congr
  intro i hi
  have e := ProvableZdr.Llama2c.Basic.Space.offset_toNat low hi
  exact cm.bytes _ (by rw [e]; omega) (by rw [e]; exact hc i hi) (by rw [e]; exact hw i hi)

theorem cm_holds (cm : CallMem z z' Chg W) {f : Field} (hf : f.Holds z)
    (hc : ∀ i < f.width, ¬ Chg (f.addr.toNat + i)) (hw : ∀ i < f.width, OutsideAll W (f.addr.toNat + i)) :
    f.Holds z' := by
  refine ⟨cm_readable cm hf.1 hc, ?_⟩
  have low := hf.1.1
  rw [cm_load cm (by simp; omega) (fun i hi => hc i (by simp at hi; omega))
    (fun i hi => hw i (by simp at hi; omega))]
  exact hf.2

end Through

/-! ## Helpers for the state after the call -/

/-- A range apart from every region and every static field is apart from every field outside the
context. -/
theorem fieldsWithout_apart_range {E : HeapEnv} {H : HeapState} (hwf : HeapLayout E H)
    {w : ProvableZdr.Llama2c.Range} (hr : ∀ r ∈ H.regions, NumDisjoint r.range w)
    (hs : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w) {f : Field}
    (hf : f ∈ H.fieldsWithout []) : NumDisjoint f.range w := by
  unfold HeapState.fieldsWithout at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((hs' | hs') | har) | hme) | hfr) | hg) | hsl) | ht
  · exact hs f (List.mem_append_left _ hs')
  · exact hs f (List.mem_append_right _ hs')
  · unfold HeapState.areaFields at har
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 har
    obtain ⟨prov, hreg⟩ := hwf.areaRegion A hA
    exact NumDisjoint.within (r := (A, 4096)) ⟨Nat.le_refl _, by dsimp only [Field.range]; omega⟩
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hr _ hreg)
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    obtain ⟨r, hr', -, hw, -⟩ := hwf.struct_within hxa
    exact NumDisjoint.within (within_trans' (metaField_within (hwf.struct_low hxa) hfx) hw)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hr r hr')
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    obtain ⟨r, hr', -, hw, -⟩ := hwf.struct_within hxa
    exact NumDisjoint.within (within_trans' (freeField_within (hwf.struct_low hxa) hfx) hw)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hr r hr')
  all_goals
    have hz : f ∈ H.groupZoneFields := by
      unfold HeapState.groupZoneFields; simp only [List.mem_append]
      first | exact .inl (.inl ‹_›) | exact .inl (.inr ‹_›) | exact .inr ‹_›
    obtain ⟨r, hr', -, h1, h2⟩ := hwf.groupZone f hz
    exact NumDisjoint.within (show Within f.range r.range from ⟨h1, h2⟩) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (hr r hr')

/-- Every region of `takeRes` lies in a region of the old heap. -/
theorem takeRes_sub {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H)
    (hres : 0 < H.ctx.availMetaAreaCount) {r : Region}
    (hr : r ∈ takeRes H.regions H.ctx.availMetaAreas H.ctx.availMetaAreaCount) :
    ∃ s ∈ H.regions, Within r.range s.range := by
  rcases mem_takeRes.1 hr with ⟨hr', -⟩ | e | e
  · exact ⟨r, hr', Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨_, hwf.reserve hres, takeRes_within hwf hres (.inl e)⟩
  · exact ⟨_, hwf.reserve hres, takeRes_within hwf hres (.inr e)⟩

/-! ## The heap after a successful `__mprotect` -/

/-- The heap after the reserve gave its first page. -/
abbrev resHeap (Hm : HeapState) : HeapState :=
  newHeap Hm Hm.ctx.availMetaAreas (takeRes Hm.regions Hm.ctx.availMetaAreas Hm.ctx.availMetaAreaCount)
    (Hm.ctx.availMetaAreaCount - 1) Hm.ctx.brk

theorem resHeap_dataPages (Hm : HeapState) : (resHeap Hm).dataPages = Hm.dataPages + 1 := by
  show ((takeRes Hm.regions _ _).map Region.dataPages).sum + Hm.spent = _
  rw [dataPages_takeRes]; unfold HeapState.dataPages; omega

/-- The call's changed page and writes miss every byte of a range apart from the page, the stack
window and `errno`. -/
theorem outside_bytes {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {p : BitVec 64}
    {w : ProvableZdr.Llama2c.Range} (hp : NumDisjoint w (p, 4096))
    (hwin : NumDisjoint w (amScratchBase c, amDepth + 8)) (herr : NumDisjoint w (errnoAddr c.tp, 4)) :
    ∀ i < w.2, ¬ InRange (p, 4096) (w.1.toNat + i) ∧
      OutsideAll [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48),
        (errnoAddr c.tp, 4)] (w.1.toNat + i) := by
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t96 : (c.call.rsp - BitVec.ofNat 64 96).toNat = c.call.rsp.toNat - 96 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  simp only [NumDisjoint, tb, amDepth] at hp hwin herr
  intro i hi
  refine ⟨by unfold InRange; dsimp only; omega, fun u hu hin => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> dsimp only at hin <;> (try rw [t48] at hin) <;> (try rw [t96] at hin) <;> omega

/-- Each outside write of the VM wrappers is separated from the old metadata links and user data. -/
theorem protected_scratch {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {w} (hw : AmRange c.H w) :
    NumDisjoint w (amScratchBase c, amDepth+8) ∧ NumDisjoint w (errnoAddr c.tp, 4) := by
  obtain ⟨r,hr,sub⟩ := hw.region pre.inv.1
  exact ⟨NumDisjoint.within sub (within_refl _) ((pre.scratchApart _ (by simp)).2.1 _ hr),
    NumDisjoint.within sub (within_refl _) ((pre.scratchApart _ (by simp)).2.1 _ hr)⟩

theorem protected_call {c : HeapCall} (pre : AmPre c c.call.args c.call.mem)
    {z z' : KernelData} {C W} (cm : CallMem z z' C W)
    (outside : ∀ w, AmRange c.H w → ∀ i < w.2, ¬ C (w.1.toNat+i) ∧ OutsideAll W (w.1.toNat+i)) :
    AmBytes c.H z z' := by
  intro w hw i hi
  obtain ⟨r,hr,sub⟩ := hw.region pre.inv.1
  have low := Nat.le_trans sub.2 (pre.inv.1.regionsLow r hr)
  have offset := toNat_add_ofNat low hi
  have safe := outside _ hw i hi
  exact cm.bytes _ (by omega) (offset ▸ safe.1) (offset ▸ safe.2)

/-- Permission changes on the first reserve page keep the old group bytes and held meta links.
The reserve can have been acquired earlier during the same metadata call. -/
theorem AtRes.protectBytes {c J v z z'} (h : AtRes c J v z) (pre : AmPre c c.call.args c.call.mem)
    (cm : CallMem z z' (InRange (J.ctx.availMetaAreas,4096))
      [(c.call.rsp-BitVec.ofNat 64 48,8),(c.call.rsp-BitVec.ofNat 64 96,48),(errnoAddr c.tp,4)]) :
    AmBytes c.H c.call.mem z' := by
  apply h.bytes.trans (protected_call pre cm ?_)
  intro w hw
  have r := h.wf.reserve h.res
  have away := apartRegion pre.inv.1 h.wf.layout hw r (fun g hg _ => h.cover g hg)
    (fun a ha => h.areas ▸ ha) (fun _ eq => by cases eq) (fun eq => by cases eq)
  have sz := Nat.le_mul_of_pos_left 4096 h.res
  have sub : Within (J.ctx.availMetaAreas,4096)
      (Region.range ⟨J.ctx.availMetaAreas,J.ctx.availMetaAreaCount*4096,.mmap,.reserve⟩) :=
    ⟨Nat.le_refl _,by dsimp only [Region.range]; omega⟩
  obtain ⟨stack,err⟩ := protected_scratch pre hw
  exact outside_bytes pre (NumDisjoint.within (within_refl _) sub away) stack err

/-- The reserve's page after a zero `__mprotect`: private anonymous, backed, read-write. -/
theorem res_page_after {c : HeapCall} {Hm : HeapState} {v : Regs} {z : KernelData}
    (h : AtRes c Hm v z) {o : CFG.Output Value KernelData Reg.count} {rs : List (KernelState × Decision)}
    (aft : AfterProtect c Hm z o rs) (ok : (word o.values 0).setWidth 32 = 0) :
    ∀ i < 4096, ∃ mp, (Memory.space o.store).mappingAt? (Hm.ctx.availMetaAreas.toNat + i) = some mp ∧
      (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧ mp.permissions = ⟨true, true, false⟩ := by
  obtain ⟨-, -, -, anon⟩ := reserve_page h
  intro i hi
  obtain ⟨mp, hmp, hb, hk⟩ := anon i hi
  rw [aft.rw ok _ ⟨by dsimp only; omega, by dsimp only; omega⟩, hmp]
  exact ⟨_, rfl, hb, hk, rfl⟩

/-- Read and write access on such a page. -/
theorem rw_of_page {code : CodeMap} {m : KernelData} {a : BitVec 64} {n : Nat}
    (low : a.toNat + n ≤ Memory.userLimit) (inj : AllInjective m)
    (pg : ∀ i < n, ∃ mp, (Memory.space m).mappingAt? (a.toNat + i) = some mp ∧
      (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧ mp.permissions = ⟨true, true, false⟩)
    (hcode : ∀ x ∈ code, x.1.toNat + 1 ≤ Memory.userLimit ∧ NumDisjoint (x.1, 1) (a, n)) :
    Readable m a n ∧ Writable code m a n := by
  have acc : ∀ access : X86.Helpers.Memory_Access_Type,
      (access = .Memory_Read ∨ access = .Memory_Write) → Accessible access m a n := by
    intro access hacc i hi
    obtain ⟨mp, hmp, ⟨q, hq⟩, hk, hpm⟩ := pg i hi
    refine ⟨mp, hmp, ?_⟩
    unfold AddressSpace.Mapping.pagePermissions
    rw [hq, hk, hpm]
    rcases hacc with rfl | rfl <;> rfl
  exact ⟨⟨low, acc _ (.inl rfl)⟩, ⟨low, acc _ (.inr rfl), fun x hx =>
    inj.apart (hcode x hx).1 low (hcode x hx).2⟩⟩

set_option maxHeartbeats 1000000 in
/-- **The heap in memory after a zero `__mprotect`.** -/
theorem res_mem_after {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtRes c Hm v z) {o : CFG.Output Value KernelData Reg.count}
    {rs : List (KernelState × Decision)} (aft : AfterProtect c Hm z o rs)
    (ok : (word o.values 0).setWidth 32 = 0) :
    HeapMem c.E o.store { Hm with regions := (takeRes Hm.regions Hm.ctx.availMetaAreas
      Hm.ctx.availMetaAreaCount), ctx := { Hm.ctx with brk := Hm.ctx.brk } } := by
  obtain ⟨al, plow, hR, -⟩ := reserve_page h
  have hwl := h.wf.layout
  have locs := location_of_perm aft.perm
  have injo : AllInjective o.store := fun x y hx hy ne cell l1 => by
    rw [locs] at l1 ⊢; exact h.inj x y hx hy ne cell l1
  have big := Nat.le_mul_of_pos_left 4096 h.res
  have pR : Within (Hm.ctx.availMetaAreas, 4096)
      (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩) :=
    ⟨Nat.le_refl _, by dsimp only [Region.range]; omega⟩
  have sw := pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)
  have se := pre.scratchApart (errnoAddr c.tp, 4) (by simp)
  have thru : ∀ {w : ProvableZdr.Llama2c.Range},
      NumDisjoint w (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩) →
      NumDisjoint w (amScratchBase c, amDepth + 8) → NumDisjoint w (errnoAddr c.tp, 4) →
      ∀ i < w.2, ¬ InRange (Hm.ctx.availMetaAreas, 4096) (w.1.toNat + i) ∧
        OutsideAll [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48),
          (errnoAddr c.tp, 4)] (w.1.toNat + i) := fun hR' hwin herr =>
    outside_bytes pre (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ pR hR') hwin herr
  have offR : ∀ r ∈ Hm.regions, r.kind ≠ .reserve → ∀ i < r.len,
      ¬ InRange (Hm.ctx.availMetaAreas, 4096) (r.base.toNat + i) := by
    intro r hr hk i hi hin
    have d := hwl.regions_disjoint hr hR (by intro e; rw [e] at hk; exact hk rfl)
    have := hin.1; have := hin.2
    simp only [NumDisjoint, Region.range] at d; dsimp only at *; omega
  refine ⟨fun f hf => ?_, fun r hr hrw => ?_, ?_⟩
  · have hfm : f ∈ Hm.fields := hf
    have hold := h.mem.fields f hfm
    have hf' : f ∈ ({ Hm with ctx := Hm.ctx } : HeapState).fields := hf
    have key : NumDisjoint f.range (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096,
        .mmap, .reserve⟩) ∧ NumDisjoint f.range (amScratchBase c, amDepth + 8) ∧
        NumDisjoint f.range (errnoAddr c.tp, 4) := by
      rcases fields_withCtx' Hm.ctx (.inl rfl) hf' with hc | hw
      · have wc := ctxField_within hc
        exact ⟨NumDisjoint.within wc ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwl.regionsCtx _ hR).symm,
          NumDisjoint.within wc ⟨Nat.le_refl _, Nat.le_refl _⟩ sw.1.symm,
          NumDisjoint.within wc ⟨Nat.le_refl _, Nat.le_refl _⟩ se.1.symm⟩
      · exact ⟨fields_apart_reserve hwl hR rfl hw,
          fieldsWithout_apart_range hwl (fun r hr => h.apart _ (by simp) r hr) sw.2.2 hw,
          fieldsWithout_apart_range hwl (fun r hr => h.apart _ (by simp) r hr) se.2.2 hw⟩
    have t := thru key.1 key.2.1 key.2.2
    exact cm_holds aft.cm hold (fun i hi => (t i hi).1) (fun i hi => (t i hi).2)
  · rcases mem_takeRes.1 hr with ⟨hr', hk⟩ | rfl | ⟨-, rfl⟩
    · obtain ⟨hrd, hwr⟩ := h.mem.rw r hr' hrw
      exact ⟨cm_readable aft.cm hrd (offR r hr' (fun e => by rw [e] at hrw; cases hrw)),
        writable_of_view (fun i hi => aft.cm.maps _ (offR r hr' (fun e => by rw [e] at hrw; cases hrw) i hi)) locs hwr⟩
    · refine rw_of_page plow injo (res_page_after h aft ok) fun x hx => ?_
      have hx' : x ∈ image.code := pre.code ▸ hx
      have cl := code_low x hx'
      have nc := h.wf.regionsCode _ hR x hx
      refine ⟨by omega, ?_⟩
      simp only [NumDisjoint]; dsimp only at nc ⊢; omega
    · cases hrw
  · obtain ⟨hrd, hwr⟩ := h.mem.ctxRW
    have offC : ∀ i < ctxSize, ¬ InRange (Hm.ctx.availMetaAreas, 4096) (ctxAddr.toNat + i) := by
      intro i hi hin
      have d := hwl.regionsCtx _ hR
      have := hin.1; have := hin.2
      simp only [NumDisjoint, Region.range] at d; dsimp only at *; omega
    exact ⟨cm_readable aft.cm hrd offC, writable_of_view (fun i hi => aft.cm.maps _ (offC i hi)) locs hwr⟩

set_option maxHeartbeats 1000000 in
/-- **The heap's pages, the kernel facts, injectivity and `errno` after a zero `__mprotect`.** -/
theorem res_data_after {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtRes c Hm v z) {o : CFG.Output Value KernelData Reg.count}
    {rs : List (KernelState × Decision)} (aft : AfterProtect c Hm z o rs) :
    HeapData c.E o.store (resHeap Hm) ∧ HeapSys o.store ∧ AllInjective o.store ∧
      ErrnoOk c.E o.store c.tp := by
  obtain ⟨al, plow, hR, -⟩ := reserve_page h
  have hwl := h.wf.layout
  have locs := location_of_perm aft.perm
  have injo : AllInjective o.store := fun x y hx hy ne cell l1 => by
    rw [locs] at l1 ⊢; exact h.inj x y hx hy ne cell l1
  obtain ⟨sp, cs, ok, pb, wpb⟩ := aft.space
  have mso : Memory.space o.store = sp := by simp only [Memory.space, cs, Option.getD_some]
  obtain ⟨spz, csz, -⟩ := h.sys.space
  have msz : Memory.space z = spz := by simp only [Memory.space, csz, Option.getD_some]
  -- a byte of a new region is a byte of an old one
  have sub : ∀ r ∈ (resHeap Hm).regions, ∀ x, r.base.toNat ≤ x → x < r.base.toNat + r.len →
      ∃ s ∈ Hm.regions, s.base.toNat ≤ x ∧ x < s.base.toNat + s.len := by
    intro r hr x h1 h2
    obtain ⟨s', hs, hw⟩ := takeRes_sub h.wf h.res hr
    have := hw.1; have := hw.2
    simp only [Region.range] at *
    exact ⟨s', hs, by omega, by omega⟩
  -- the tp word and errno
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  have big := Nat.le_mul_of_pos_left 4096 h.res
  have pR : Within (Hm.ctx.availMetaAreas, 4096)
      (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩) :=
    ⟨Nat.le_refl _, by dsimp only [Region.range]; omega⟩
  have atp := h.apart (c.tp, 8) (by simp) _ hR
  have aer := h.apart (errnoAddr c.tp, 4) (by simp) _ hR
  have tpw : NumDisjoint (c.tp, 8) (amScratchBase c, amDepth + 8) := pre.tlsApart.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨Musl.CallsReady.of_kernelKept h.sys.ready aft.cm.kernel, ⟨sp, cs, ok⟩,
    allocated_of_view h.sys.allocated locs aft.next aft.cm.files.1, aft.files,
    aft.cm.kernel.currentProcess ▸ h.sys.process⟩, injo, ?_⟩
  · -- the data budget
    have b := h.data.budget
    have hdp := resHeap_dataPages Hm
    have e1 : spaceDataPages (Memory.space o.store) ≤ spaceDataPages (Memory.space z) + 1 := by
      rw [mso]; exact wpb
    show spaceDataPages (Memory.space o.store) ≤ Hm.dataBase + (resHeap Hm).dataPages
    omega
  · intro r hr x h1 h2 q off hl
    obtain ⟨s', hs, k1, k2⟩ := sub r hr x h1 h2
    rw [locs] at hl
    rw [aft.cm.files.1]
    exact h.data.noFile s' hs x k1 k2 q off hl
  · intro r hr x h1 h2
    obtain ⟨s', hs, k1, k2⟩ := sub r hr x h1 h2
    obtain ⟨mp, hmp, hb, hk⟩ := h.data.regionsAnon s' hs x k1 k2
    rcases aft.perm x with e | e <;> rw [e, hmp]
    · exact ⟨mp, rfl, hb, hk⟩
    · exact ⟨_, rfl, hb, hk⟩
  · intro x hx
    refine ⟨(h.data.foreignMapped x hx).1, fun i hi => ?_⟩
    have := (h.data.foreignMapped x hx).2 i hi
    rcases aft.perm (x.1.toNat + i) with e | e <;> rw [e]
    · exact this
    · intro hn; cases hm : (Memory.space z).mappingAt? (x.1.toNat + i) with
      | none => exact this hm
      | some _ => rw [hm] at hn; cases hn
  · intro sp' hs'
    rw [cs] at hs'; cases hs'
    have := h.data.brk spz csz
    rw [pb, msz]
    exact this
  · -- errno's readiness
    have nTp : ∀ i < 8, ¬ InRange (Hm.ctx.availMetaAreas, 4096) (c.tp.toNat + i) ∧
        OutsideAll [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48),
          (errnoAddr c.tp, 4)] (c.tp.toNat + i) :=
      outside_bytes pre (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ pR atp.symm) tpw
        (by simp only [NumDisjoint, ee]; omega)
    have nEr : ∀ i < 4, ¬ InRange (Hm.ctx.availMetaAreas, 4096) ((errnoAddr c.tp).toNat + i) :=
      fun i hi hin => by
        have := hin.1; have := hin.2
        simp only [NumDisjoint, Region.range] at aer; dsimp only at *; omega
    refine ⟨cm_readable aft.cm h.errno.1 (fun i hi => (nTp i hi).1), ?_,
      cm_readable aft.cm h.errno.2.2.1 nEr,
      writable_of_view (fun i hi => aft.cm.maps _ (nEr i hi)) locs h.errno.2.2.2⟩
    rw [cm_load aft.cm (by omega) (fun i hi => (nTp i hi).1) (fun i hi => (nTp i hi).2)]
    exact h.errno.2.1

/-- The frame's words (`rsp - 24` to the return address) miss the call's page and writes. -/
theorem frame_bytes_out {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtRes c Hm v z) {k : Nat} (hk : k ≤ 24) :
    ∀ i < 8, ¬ InRange (Hm.ctx.availMetaAreas, 4096) ((c.call.rsp - BitVec.ofNat 64 k).toNat + i) ∧
      OutsideAll [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48),
        (errnoAddr c.tp, 4)] ((c.call.rsp - BitVec.ofNat 64 k).toNat + i) := by
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have tk : (c.call.rsp - BitVec.ofNat 64 k).toNat = c.call.rsp.toNat - k :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t96 : (c.call.rsp - BitVec.ofNat 64 96).toNat = c.call.rsp.toNat - 96 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  obtain ⟨-, -, hR, -⟩ := reserve_page h
  have big := Nat.le_mul_of_pos_left 4096 h.res
  have aw := h.apart (amScratchBase c, amDepth + 8) (by simp) _ hR
  have ae := pre.tlsApart.2
  simp only [NumDisjoint, Region.range, tb, amDepth] at aw ae
  intro i hi
  rw [tk]
  refine ⟨fun hin => by have := hin.1; have := hin.2; dsimp only at *; omega, fun u hu hin => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> dsimp only at hin <;> (try rw [t48] at hin) <;>
    (try rw [t96] at hin) <;> omega

set_option maxHeartbeats 2000000 in
/-- **A zero `__mprotect`: blocks 19 and 20 to the area's tail** (block 31, `AtTail`). -/
theorem res_success {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtRes c Hm v z) {o : CFG.Output Value KernelData Reg.count}
    {rs : List (KernelState × Decision)} (aft : AfterProtect c Hm z o rs)
    (ck : ProvableZdr.Llama2c.CalleeSavedKept v o.values) (ok : (word o.values 0).setWidth 32 = 0)
    (s : List (Frame KernelData)) :
    ∃ k v₂, k ≤ 30 ∧ StepsN image k (blk 19 Fn.__malloc_alloc_meta.b19 o.values o.store s)
        (blk 31 Fn.__malloc_alloc_meta.b31 v₂ o.store s) ∧
      AtTail c Hm Hm.ctx.availMetaAreas (takeRes Hm.regions Hm.ctx.availMetaAreas Hm.ctx.availMetaAreaCount)
        (Hm.ctx.availMetaAreaCount - 1) Hm.ctx.brk v₂ o.store := by
  have code := pre.code
  have hs := pre.stack.1
  unfold amDepth at hs
  obtain ⟨al, plow, hR, -⟩ := reserve_page h
  have hwl := h.wf.layout
  have mem' := res_mem_after pre h aft ok
  obtain ⟨data', sys', inj', errno'⟩ := res_data_after pre h aft
  have locs := location_of_perm aft.perm
  have big := Nat.le_mul_of_pos_left 4096 h.res
  -- blocks 19 and 20
  obtain ⟨v₁, st19, k₁⟩ := b19_step o.values o.store s
  rw [if_pos ok] at st19
  have r40 : Readable o.store (ctxAddr + BitVec.ofNat 64 40) 8 := (ctx_rw mem' (by decide)).1
  obtain ⟨v₂, st20, e0₂, e12₂, k₂⟩ := b20_step v₁ o.store s r40
  have p19 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st19
  have p20 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st20
  have l40 : memLoad o.store (ctxAddr + BitVec.ofNat 64 40) 64 =
      BitVec.ofNat 64 Hm.ctx.availMetaAreaCount := ctx_load mem' (by simp [HeapState.ctxFields])
  have nlt : Hm.ctx.availMetaAreaCount < 2 ^ 64 := by
    have := h.wf.regionsLow _ hR; dsimp only at this; unfold Memory.userLimit at this; omega
  -- the registers
  have g (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h12 : i ≠ 12) (h19 : i ≠ 19) :
      v₂[i] = o.values[i] := (k₂ i hi h0 h12).trans (k₁ i hi h19)
  have fr₂ : AmFrame c.call v₂ o.store := by
    have w (k : Nat) (hk : k ≤ 24) := frame_bytes_out pre h hk
    have f0' := w 0 (by decide)
    have e0 : (c.call.rsp - BitVec.ofNat 64 0).toNat = c.call.rsp.toNat := by
      rw [ProvableZdr.Llama2c.rsp_sub_toNat (Nat.zero_le _)]; rfl
    have f0 : ∀ i < 8, ¬ InRange (Hm.ctx.availMetaAreas, 4096) (c.call.rsp.toNat + i) ∧
        OutsideAll [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48),
          (errnoAddr c.tp, 4)] (c.call.rsp.toNat + i) := fun i hi => by rw [← e0]; exact f0' i hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨cm_readable aft.cm h.frame.rbx.1 (fun i hi => ((w 24 (by decide)) i hi).1), ?_⟩,
      ⟨cm_readable aft.cm h.frame.rbp.1 (fun i hi => ((w 16 (by decide)) i hi).1), ?_⟩,
      ⟨cm_readable aft.cm h.frame.r12.1 (fun i hi => ((w 8 (by decide)) i hi).1), ?_⟩,
      ⟨cm_readable aft.cm h.frame.ret.1 (fun i hi => (f0 i hi).1), ?_⟩, h.frame.low⟩
    · rw [show word v₂ 4 = word o.values 4 from congrArg (Value.get 64) (g 4 (by decide) (by decide) (by decide) (by decide))]
      exact aft.regs
    · rw [show word v₂ 13 = word o.values 13 from congrArg (Value.get 64) (g 13 (by decide) (by decide) (by decide) (by decide)),
        ck.2.2.2.1, h.frame.r13]
    · rw [show word v₂ 14 = word o.values 14 from congrArg (Value.get 64) (g 14 (by decide) (by decide) (by decide) (by decide)),
        ck.2.2.2.2.1, h.frame.r14]
    · rw [show word v₂ 15 = word o.values 15 from congrArg (Value.get 64) (g 15 (by decide) (by decide) (by decide) (by decide)),
        ck.2.2.2.2.2.1, h.frame.r15]
    · refine Eq.trans ?_ (ck.2.2.2.2.2.2.trans h.frame.ctl)
      exact ProvableZdr.Llama2c.savedControls_of_eq (congrArg (Value.get 64) (g 53 (by decide) (by decide) (by decide) (by decide)))
        (by rw [g 39 (by decide) (by decide) (by decide) (by decide)])
    · change memLoad o.store (c.call.rsp - BitVec.ofNat 64 24) 64 = _
      rw [cm_load aft.cm h.frame.rbx.1.1 (fun i hi => ((w 24 (by decide)) i hi).1)
        (fun i hi => ((w 24 (by decide)) i hi).2)]; exact h.frame.rbx.2
    · change memLoad o.store (c.call.rsp - BitVec.ofNat 64 16) 64 = _
      rw [cm_load aft.cm h.frame.rbp.1.1 (fun i hi => ((w 16 (by decide)) i hi).1)
        (fun i hi => ((w 16 (by decide)) i hi).2)]; exact h.frame.rbp.2
    · change memLoad o.store (c.call.rsp - BitVec.ofNat 64 8) 64 = _
      rw [cm_load aft.cm h.frame.r12.1.1 (fun i hi => ((w 8 (by decide)) i hi).1)
        (fun i hi => ((w 8 (by decide)) i hi).2)]; exact h.frame.r12.2
    · rw [cm_load aft.cm h.frame.ret.1.1 (fun i hi => (f0 i hi).1) (fun i hi => (f0 i hi).2)]
      exact h.frame.ret.2
  -- facts about the new regions
  have pR : Within (Hm.ctx.availMetaAreas, 4096)
      (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩) :=
    ⟨Nat.le_refl _, by dsimp only [Region.range]; omega⟩
  have hArea : (⟨Hm.ctx.availMetaAreas, 4096, .mmap, .metaArea⟩ : Region) ∈
      takeRes Hm.regions Hm.ctx.availMetaAreas Hm.ctx.availMetaAreaCount := mem_takeRes.2 (.inr (.inl rfl))
  have hs₂ := pre.stack.1
  unfold amDepth at hs₂
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs₂
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t96 : (c.call.rsp - BitVec.ofNat 64 96).toNat = c.call.rsp.toNat - 96 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  refine ⟨_, v₂, ?bound, p19.trans p20, ⟨fr₂, ?_, ?_, mem', inj', hwl, takeRes_wf h.wf h.init h.res,
    data', sys', errno', ?_, mem'.rw _ hArea rfl, ⟨.mmap, hArea⟩, ?_, ?_, ?_, ?_, ?_, h.init, h.metas,
    h.slots, h.rings, h.frees, h.base, ?_, ?_, ?_, h.areas, h.protectBytes pre aft.cm,
    h.placement.sub (fun _ hr => takeRes_sub h.wf h.res hr),
    (RegionCoverage.of_members h.cover).trans (takeRes_coverage h.wf h.res)⟩⟩
  case bound =>
    show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 19).length - 0) +
      max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 20).length - 0) ≤ 30
    decide
  · rw [show word v₂ 5 = word o.values 5 from congrArg (Value.get 64) (g 5 (by decide) (by decide) (by decide) (by decide)),
      ck.2.1, h.r5]
  · rw [e12₂, l40]; exact ofNat_pred h.res nlt
  · -- the frame of the calls so far
    refine h.sofar.then_call aft.cm (fun x hx => ⟨_, List.mem_append_right _ hArea, hx⟩) ?_ ?_
    · intro w hw x hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      left
      rcases hw with rfl | rfl | rfl
      · refine ⟨(amScratchBase c, amDepth), by simp [amWrites], ?_⟩
        unfold InRange at hin ⊢; dsimp only at hin ⊢; rw [t48] at hin; rw [tb]; unfold amDepth; omega
      · refine ⟨(amScratchBase c, amDepth), by simp [amWrites], ?_⟩
        unfold InRange at hin ⊢; dsimp only at hin ⊢; rw [t96] at hin; rw [tb]; unfold amDepth; omega
      · exact ⟨(errnoAddr c.tp, 4), by simp [amWrites], hin⟩
    · intro r hr x hin
      by_cases hk : r.kind = .reserve
      · rcases h.resOld r hr hk with hc | rfl
        · exact ⟨r, List.mem_append_left _ hc, hin⟩
        · unfold InRange at hin; simp only [Region.range] at hin
          by_cases hx : x < Hm.ctx.availMetaAreas.toNat + 4096
          · exact ⟨_, List.mem_append_right _ hArea, by unfold InRange; dsimp only [Region.range]; omega⟩
          · have e4 : (Hm.ctx.availMetaAreas + 4096).toNat = Hm.ctx.availMetaAreas.toNat + 4096 :=
              toNat_add_small (c := 4096) (by unfold Memory.userLimit at plow; omega)
            have n1 : 1 < Hm.ctx.availMetaAreaCount := by omega
            refine ⟨_, List.mem_append_right _ (mem_takeRes.2 (.inr (.inr ⟨n1, rfl⟩))), ?_⟩
            unfold InRange; dsimp only [Region.range]; rw [e4]
            have m : (Hm.ctx.availMetaAreaCount - 1) * 4096 = Hm.ctx.availMetaAreaCount * 4096 - 4096 := by
              rw [Nat.sub_mul, Nat.one_mul]
            rw [m]; omega
      · exact ⟨r, List.mem_append_right _ (mem_takeRes.2 (.inl ⟨hr, fun eq => hk (congrArg Region.kind eq)⟩)), hin⟩
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩
      (NumDisjoint.within pR ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwl.regionsCtx _ hR))
  · intro f hf
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ pR (fields_apart_reserve hwl hR rfl hf)
  · exact NumDisjoint.within pR ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.apart _ (by simp) _ hR)
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ pR (h.apart _ (by simp) _ hR).symm
  · -- the old tail's `next` word
    intro hT
    have hne : Hm.areas ≠ [] := by
      intro e; apply hT; unfold HeapState.tail; rw [e]; rfl
    have hA := tail_mem hne
    obtain ⟨pv, hmr⟩ := h.wf.areaRegion _ hA
    obtain ⟨pc, hcr⟩ := pre.inv.1.areaRegion _ (h.areas ▸ hA)
    have hlow := h.wf.regionsLow _ hmr
    dsimp only at hlow
    have e8 : (Hm.tail + 8).toNat = Hm.tail.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold Memory.userLimit at hlow; omega)
    have w8 : Within (Hm.tail + 8, 8) (Region.range ⟨Hm.tail, 4096, pv, .metaArea⟩) :=
      ⟨by dsimp only [Region.range]; omega, by dsimp only [Region.range]; omega⟩
    have dR : NumDisjoint (Region.range ⟨Hm.tail, 4096, pv, .metaArea⟩)
        (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩) :=
      hwl.regions_disjoint hmr hR (by intro e; injection e with _ _ _ e4; cases e4)
    obtain ⟨-, hwr⟩ := h.mem.rw _ hmr rfl
    have off8 : ∀ i < 8, ¬ InRange (Hm.ctx.availMetaAreas, 4096) ((Hm.tail + 8).toNat + i) := by
      intro i hi hin
      have := hin.1; have := hin.2
      simp only [NumDisjoint, Region.range] at dR; dsimp only at *; omega
    refine ⟨writable_of_view (fun i hi => aft.cm.maps _ (off8 i hi)) locs
        (hwr.sub (by dsimp only; rw [e8]; omega) (by dsimp only; rw [e8]; omega)),
      fun f hf => areaNext_apart hwl hA hf,
      NumDisjoint.within w8 pR dR, NumDisjoint.within w8 ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwl.regionsCtx _ hmr),
      NumDisjoint.within w8 ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.apart _ (by simp) _ hmr),
      NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ w8 (h.apart _ (by simp) _ hmr).symm,
      _, hcr, ⟨by dsimp only [Region.range]; omega, by dsimp only [Region.range]; omega⟩⟩
  · intro g hg hk
    rcases mem_takeRes.1 hg with ⟨hg', -⟩ | rfl | ⟨-, rfl⟩
    · exact h.groupsOut g hg' hk
    · obtain ⟨o', ho⟩ := hk; cases ho
    · obtain ⟨o', ho⟩ := hk; cases ho
  · intro g hg hk
    exact mem_takeRes.2 (.inl ⟨h.cover g hg, by obtain ⟨o', ho⟩ := hk; intro eq; rw [congrArg Region.kind eq] at ho; cases ho⟩)
  · rw [resHeap_dataPages]; have := h.pages; omega

/-! ## The failure of `__mprotect` -/

/-- The memory part of `AfterProtect`, at any store `z'`. -/
structure ProtMem (c : HeapCall) (Hm : HeapState) (z z' : KernelData) : Prop where
  cm : CallMem z z' (InRange (Hm.ctx.availMetaAreas, 4096))
    [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48), (errnoAddr c.tp, 4)]
  perm : ∀ x, (Memory.space z').mappingAt? x = (Memory.space z).mappingAt? x ∨
    (Memory.space z').mappingAt? x = ((Memory.space z).mappingAt? x).map
      fun m => { m with permissions := ⟨true, true, false⟩ }
  space : ∃ sp, z'.currentSpace? = some sp ∧ ProvableZdr.Llama2c.Basic.Space.RegionsOk sp ∧
    sp.programBreak = (Memory.space z).programBreak ∧
    spaceDataPages sp ≤ spaceDataPages (Memory.space z) + 1
  next : z'.backing.nextPage = z.backing.nextPage
  files : ProvableZdr.Llama2c.Basic.Space.FilesApart z'

theorem AfterProtect.mem {c : HeapCall} {Hm : HeapState} {z : KernelData}
    {o : CFG.Output Value KernelData Reg.count} {rs : List (KernelState × Decision)}
    (aft : AfterProtect c Hm z o rs) : ProtMem c Hm z o.store :=
  ⟨aft.cm, aft.perm, aft.space, aft.next, aft.files⟩

/-- A store into the call's return slot after. -/
theorem ProtMem.store {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z z' : KernelData} (h : AtRes c Hm v z) (pm : ProtMem c Hm z z') (val : BitVec 64) :
    ProtMem c Hm z (memStore z' (c.call.rsp - BitVec.ofNat 64 48) val) := by
  have kb : KeptBytes z' (memStore z' (c.call.rsp - BitVec.ofNat 64 48) val)
      [(c.call.rsp - BitVec.ofNat 64 48, 8)] := KeptBytes.store z' _ _
  obtain ⟨b, hb⟩ := kb.eq
  have locs := location_of_perm pm.perm
  have inj' : AllInjective z' := fun x y hx hy ne cell l1 => by
    rw [locs] at l1 ⊢; exact h.inj x y hx hy ne cell l1
  obtain ⟨sp, cs, ok, pb, wp⟩ := pm.space
  have hs := pre.stack.1
  unfold amDepth at hs
  have st : amDepth ≤ c.call.rsp.toNat ∧ Readable z (amScratchBase c) amDepth ∧
      Writable c.E.code z (amScratchBase c) amDepth := ⟨pre.stack.1, h.win.1, h.win.2⟩
  have w48 := win st (k := 48) (n := 8) (by decide) (by decide)
  obtain ⟨-, -, hR, -⟩ := reserve_page h
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have big := Nat.le_mul_of_pos_left 4096 h.res
  have aw := h.apart (amScratchBase c, amDepth + 8) (by simp) _ hR
  simp only [NumDisjoint, Region.range, tb, amDepth] at aw
  have off48 : ∀ i < 8, ¬ InRange (Hm.ctx.availMetaAreas, 4096) ((c.call.rsp - BitVec.ofNat 64 48).toNat + i) :=
    fun i hi hin => by have := hin.1; have := hin.2; rw [t48] at *; dsimp only at *; omega
  have w48' : Writable c.E.code z' (c.call.rsp - BitVec.ofNat 64 48) 8 :=
    writable_of_view (fun i hi => pm.cm.maps _ (off48 i hi)) locs w48.2
  have cmS := CallMem.of_kept kb inj' pm.files ⟨sp, cs⟩ (fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact w48') (InRange (Hm.ctx.availMetaAreas, 4096))
  refine ⟨(pm.cm.trans cmS).mono (fun x hx => hx.elim id id) (fun x hx w hw => hx w (by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hw
      · simp)), fun x => by rw [hb]; exact pm.perm x, ⟨sp, by rw [hb]; exact cs, ok, pb, wp⟩,
    by rw [kb.nextPage]; exact pm.next, ?_⟩
  intro x m q hm hw hb'
  rw [hb] at hm ⊢
  exact pm.files x m q hm hw hb'

/-- The heap after a failed `__mprotect`: one more spent page. -/
abbrev failHeap (Hm : HeapState) : HeapState := { Hm with spent := Hm.spent + 1 }

theorem _root_.ProvableZdr.Mallocng.HeapWF.withSpent {E : HeapEnv} {H : HeapState} (h : HeapWF E H) (k : Nat) :
    HeapWF E { H with spent := k } := { h with }

set_option maxHeartbeats 2000000 in
/-- **The heap after a failed `__mprotect`**, at any store with the call's memory facts. -/
theorem res_fail_heap {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z z' : KernelData} (h : AtRes c Hm v z) (pm : ProtMem c Hm z z') :
    HeapInv c.E z' (failHeap Hm) ∧ HeapSys z' ∧ AllInjective z' ∧ ErrnoOk c.E z' c.tp ∧
      HeapFrameW c.H (amWrites c) c.call.mem z' (failHeap Hm) := by
  obtain ⟨al, plow, hR, -⟩ := reserve_page h
  have hwl := h.wf.layout
  have locs := location_of_perm pm.perm
  have injo : AllInjective z' := fun x y hx hy ne cell l1 => by
    rw [locs] at l1 ⊢; exact h.inj x y hx hy ne cell l1
  have big := Nat.le_mul_of_pos_left 4096 h.res
  have pR : Within (Hm.ctx.availMetaAreas, 4096)
      (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩) :=
    ⟨Nat.le_refl _, by dsimp only [Region.range]; omega⟩
  have sw := pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)
  have se := pre.scratchApart (errnoAddr c.tp, 4) (by simp)
  have thru : ∀ {w : ProvableZdr.Llama2c.Range},
      NumDisjoint w (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩) →
      NumDisjoint w (amScratchBase c, amDepth + 8) → NumDisjoint w (errnoAddr c.tp, 4) →
      ∀ i < w.2, ¬ InRange (Hm.ctx.availMetaAreas, 4096) (w.1.toNat + i) ∧
        OutsideAll [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48),
          (errnoAddr c.tp, 4)] (w.1.toNat + i) := fun hR' hwin herr =>
    outside_bytes pre (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ pR hR') hwin herr
  have offR : ∀ r ∈ Hm.regions, r.kind ≠ .reserve → ∀ i < r.len,
      ¬ InRange (Hm.ctx.availMetaAreas, 4096) (r.base.toNat + i) := by
    intro r hr hk i hi hin
    have d := hwl.regions_disjoint hr hR (by intro e; rw [e] at hk; exact hk rfl)
    have := hin.1; have := hin.2
    simp only [NumDisjoint, Region.range] at d; dsimp only at *; omega
  obtain ⟨sp, cs, ok, pb, wpb⟩ := pm.space
  have mso : Memory.space z' = sp := by simp only [Memory.space, cs, Option.getD_some]
  obtain ⟨spz, csz, -⟩ := h.sys.space
  have msz : Memory.space z = spz := by simp only [Memory.space, csz, Option.getD_some]
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  have atp := h.apart (c.tp, 8) (by simp) _ hR
  have aer := h.apart (errnoAddr c.tp, 4) (by simp) _ hR
  have tpw : NumDisjoint (c.tp, 8) (amScratchBase c, amDepth + 8) := pre.tlsApart.1
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t96 : (c.call.rsp - BitVec.ofNat 64 96).toNat = c.call.rsp.toNat - 96 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  refine ⟨⟨h.wf.withSpent _, ⟨fun f hf => ?_, fun r hr hrw => ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩,
    ⟨Musl.CallsReady.of_kernelKept h.sys.ready pm.cm.kernel, ⟨sp, cs, ok⟩,
      allocated_of_view h.sys.allocated locs pm.next pm.cm.files.1, pm.files,
      pm.cm.kernel.currentProcess ▸ h.sys.process⟩, injo, ?_, ?_⟩
  · have hold := h.mem.fields f hf
    have hf' : f ∈ ({ Hm with ctx := Hm.ctx } : HeapState).fields := hf
    have key : NumDisjoint f.range (Region.range ⟨Hm.ctx.availMetaAreas, Hm.ctx.availMetaAreaCount * 4096,
        .mmap, .reserve⟩) ∧ NumDisjoint f.range (amScratchBase c, amDepth + 8) ∧
        NumDisjoint f.range (errnoAddr c.tp, 4) := by
      rcases fields_withCtx' Hm.ctx (.inl rfl) hf' with hc | hw
      · have wc := ctxField_within hc
        exact ⟨NumDisjoint.within wc ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwl.regionsCtx _ hR).symm,
          NumDisjoint.within wc ⟨Nat.le_refl _, Nat.le_refl _⟩ sw.1.symm,
          NumDisjoint.within wc ⟨Nat.le_refl _, Nat.le_refl _⟩ se.1.symm⟩
      · exact ⟨fields_apart_reserve hwl hR rfl hw,
          fieldsWithout_apart_range hwl (fun r hr => h.apart _ (by simp) r hr) sw.2.2 hw,
          fieldsWithout_apart_range hwl (fun r hr => h.apart _ (by simp) r hr) se.2.2 hw⟩
    have t := thru key.1 key.2.1 key.2.2
    exact cm_holds pm.cm hold (fun i hi => (t i hi).1) (fun i hi => (t i hi).2)
  · have hk : r.kind ≠ .reserve := by intro e; rw [e] at hrw; cases hrw
    obtain ⟨hrd, hwr⟩ := h.mem.rw r hr hrw
    exact ⟨cm_readable pm.cm hrd (offR r hr hk),
      writable_of_view (fun i hi => pm.cm.maps _ (offR r hr hk i hi)) locs hwr⟩
  · obtain ⟨hrd, hwr⟩ := h.mem.ctxRW
    have offC : ∀ i < ctxSize, ¬ InRange (Hm.ctx.availMetaAreas, 4096) (ctxAddr.toNat + i) := by
      intro i hi hin
      have d := hwl.regionsCtx _ hR
      have := hin.1; have := hin.2
      simp only [NumDisjoint, Region.range] at d; dsimp only at *; omega
    exact ⟨cm_readable pm.cm hrd offC, writable_of_view (fun i hi => pm.cm.maps _ (offC i hi)) locs hwr⟩
  · have b := h.data.budget
    have e1' : spaceDataPages (Memory.space z') ≤ spaceDataPages (Memory.space z) + 1 := by
      rw [mso]; exact wpb
    show spaceDataPages (Memory.space z') ≤ Hm.dataBase +
      ((Hm.regions.map Region.dataPages).sum + (Hm.spent + 1))
    unfold HeapState.dataPages at b; omega
  · intro r hr x h1 h2 q off hl
    rw [locs] at hl; rw [pm.cm.files.1]
    exact h.data.noFile r hr x h1 h2 q off hl
  · intro r hr x h1 h2
    obtain ⟨mp, hmp, hb, hk⟩ := h.data.regionsAnon r hr x h1 h2
    rcases pm.perm x with e | e <;> rw [e, hmp]
    · exact ⟨mp, rfl, hb, hk⟩
    · exact ⟨_, rfl, hb, hk⟩
  · intro x hx
    refine ⟨(h.data.foreignMapped x hx).1, fun i hi => ?_⟩
    have := (h.data.foreignMapped x hx).2 i hi
    rcases pm.perm (x.1.toNat + i) with e | e <;> rw [e]
    · exact this
    · intro hn; cases hm : (Memory.space z).mappingAt? (x.1.toNat + i) with
      | none => exact this hm
      | some _ => rw [hm] at hn; cases hn
  · intro sp' hs'
    rw [cs] at hs'; cases hs'
    rw [pb, msz]
    exact h.data.brk spz csz
  · have nTp : ∀ i < 8, ¬ InRange (Hm.ctx.availMetaAreas, 4096) (c.tp.toNat + i) ∧
        OutsideAll [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48),
          (errnoAddr c.tp, 4)] (c.tp.toNat + i) :=
      outside_bytes pre (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ pR atp.symm) tpw
        (by simp only [NumDisjoint, ee]; omega)
    have nEr : ∀ i < 4, ¬ InRange (Hm.ctx.availMetaAreas, 4096) ((errnoAddr c.tp).toNat + i) :=
      fun i hi hin => by
        have := hin.1; have := hin.2
        simp only [NumDisjoint, Region.range] at aer; dsimp only at *; omega
    refine ⟨cm_readable pm.cm h.errno.1 (fun i hi => (nTp i hi).1), ?_,
      cm_readable pm.cm h.errno.2.2.1 nEr,
      writable_of_view (fun i hi => pm.cm.maps _ (nEr i hi)) locs h.errno.2.2.2⟩
    rw [cm_load pm.cm (by omega) (fun i hi => (nTp i hi).1) (fun i hi => (nTp i hi).2)]
    exact h.errno.2.1
  · refine h.sofar.then_call pm.cm (fun x hx => ⟨_, List.mem_append_right _ hR, ?_⟩) ?_
      (fun r hr x hin => ⟨r, List.mem_append_right _ hr, hin⟩)
    · have := hx.1; have := hx.2
      unfold InRange; dsimp only [Region.range] at *; omega
    · intro w hw x hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      left
      rcases hw with rfl | rfl | rfl
      · refine ⟨(amScratchBase c, amDepth), by simp [amWrites], ?_⟩
        unfold InRange at hin ⊢; dsimp only at hin ⊢; rw [t48] at hin; rw [tb]; unfold amDepth; omega
      · refine ⟨(amScratchBase c, amDepth), by simp [amWrites], ?_⟩
        unfold InRange at hin ⊢; dsimp only at hin ⊢; rw [t96] at hin; rw [tb]; unfold amDepth; omega
      · exact ⟨(errnoAddr c.tp, 4), by simp [amWrites], hin⟩

/-- **The frame after `__mprotect`**, at any store with the call's memory facts. -/
theorem frame_after {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z z' : KernelData} (h : AtRes c Hm v z) (pm : ProtMem c Hm z z') {w : Regs}
    (ck : ProvableZdr.Llama2c.CalleeSavedKept v w) (r4 : word w 4 = c.call.rsp - 40) : AmFrame c.call w z' := by
  have wb (k : Nat) (hk : k ≤ 24) := frame_bytes_out pre h hk
  have f0' := wb 0 (by decide)
  have e0 : (c.call.rsp - BitVec.ofNat 64 0).toNat = c.call.rsp.toNat := by
    rw [ProvableZdr.Llama2c.rsp_sub_toNat (Nat.zero_le _)]; rfl
  have f0 : ∀ i < 8, ¬ InRange (Hm.ctx.availMetaAreas, 4096) (c.call.rsp.toNat + i) ∧
      OutsideAll [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 96, 48),
        (errnoAddr c.tp, 4)] (c.call.rsp.toNat + i) := fun i hi => by rw [← e0]; exact f0' i hi
  refine ⟨r4, ck.2.2.2.1.trans h.frame.r13, ck.2.2.2.2.1.trans h.frame.r14,
    ck.2.2.2.2.2.1.trans h.frame.r15, ck.2.2.2.2.2.2.trans h.frame.ctl,
    ⟨cm_readable pm.cm h.frame.rbx.1 (fun i hi => ((wb 24 (by decide)) i hi).1), ?_⟩,
    ⟨cm_readable pm.cm h.frame.rbp.1 (fun i hi => ((wb 16 (by decide)) i hi).1), ?_⟩,
    ⟨cm_readable pm.cm h.frame.r12.1 (fun i hi => ((wb 8 (by decide)) i hi).1), ?_⟩,
    ⟨cm_readable pm.cm h.frame.ret.1 (fun i hi => (f0 i hi).1), ?_⟩, h.frame.low⟩
  · change memLoad z' (c.call.rsp - BitVec.ofNat 64 24) 64 = _
    rw [cm_load pm.cm h.frame.rbx.1.1 (fun i hi => ((wb 24 (by decide)) i hi).1)
      (fun i hi => ((wb 24 (by decide)) i hi).2)]; exact h.frame.rbx.2
  · change memLoad z' (c.call.rsp - BitVec.ofNat 64 16) 64 = _
    rw [cm_load pm.cm h.frame.rbp.1.1 (fun i hi => ((wb 16 (by decide)) i hi).1)
      (fun i hi => ((wb 16 (by decide)) i hi).2)]; exact h.frame.rbp.2
  · change memLoad z' (c.call.rsp - BitVec.ofNat 64 8) 64 = _
    rw [cm_load pm.cm h.frame.r12.1.1 (fun i hi => ((wb 8 (by decide)) i hi).1)
      (fun i hi => ((wb 8 (by decide)) i hi).2)]; exact h.frame.r12.2
  · rw [cm_load pm.cm h.frame.ret.1.1 (fun i hi => (f0 i hi).1) (fun i hi => (f0 i hi).2)]
    exact h.frame.ret.2

set_option maxHeartbeats 1000000 in
/-- **A failed `__mprotect`'s return**: block 42 finds `errno` other than `ENOSYS`, block 43 goes to
the epilogue, which returns 0. -/
theorem res_fail_tail {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z z' : KernelData} (h : AtRes c Hm v z) (pm : ProtMem c Hm z z') {v₃ : Regs}
    (fr : AmFrame c.call v₃ z') (e0 : word v₃ 0 = errnoAddr c.tp) (rbx : word v₃ 3 = 0)
    (ne38 : memLoad z' (errnoAddr c.tp) 32 ≠ 38) :
    ∃ o, ExecWithin image 30 (blk 42 Fn.__malloc_alloc_meta.b42 v₃ z' []) o ∧ AmHeapPost c o (failHeap Hm) := by
  obtain ⟨inv, sys, inj, errno, frame⟩ := res_fail_heap pre h pm
  obtain ⟨v₄, st42, k₄⟩ := b42_step v₃ z' [] (by rw [e0]; exact errno.2.2.1)
  rw [e0, if_neg ne38] at st42
  obtain ⟨v₅, st43, k₅⟩ := b43_step v₄ z' []
  have g (i : Nat) (hi : i < Reg.count) (h19 : i ≠ 19) : v₅[i] = v₃[i] := (k₅ i hi).trans (k₄ i hi h19)
  have fr₅ : AmFrame c.call v₅ z' := fr.regs (g 4 (by decide) (by decide)) (g 13 (by decide) (by decide))
    (g 14 (by decide) (by decide)) (g 15 (by decide) (by decide)) (g 39 (by decide) (by decide))
    (g 53 (by decide) (by decide))
  obtain ⟨o, ex, ret, store, res⟩ := am_return fr₅
  have r0 : word o.values 0 = 0 := by
    rw [res, show word v₅ 3 = word v₃ 3 from congrArg (Value.get 64) (g 3 (by decide) (by decide)), rbx]
  refine ⟨o, ((ExecWithin.step func_am (N := 12) (by decide) (by decide) st42
    (ExecWithin.step func_am (N := 12) (by decide) (by decide) st43 ex))).mono (by omega),
    ⟨ret, store ▸ inv, store ▸ inj, store ▸ errno, store ▸ frame, store ▸ sys, h.base, ?_, ?_, ?_, store ▸ h.protectBytes pre pm.cm, h.placement,RegionCoverage.of_members h.cover⟩⟩
  · show (Hm.regions.map Region.dataPages).sum + (Hm.spent + 1) ≤ c.H.dataPages + 2
    have := h.pages; unfold HeapState.dataPages at this ⊢; omega
  · refine ⟨h.metas, h.slots, h.rings, h.init, h.groupsOut, fun g hg hk => h.cover g hg,
      .inl (by show Hm.frees.map _ = c.H.frees.map _; rw [h.frees]), fun hr => absurd r0 hr,
        by rw [r0]; exact fullArea_holds h.areas h.avail⟩
  · intro hr; exact absurd r0 hr

end ProvableZdr.Mallocng.AM
