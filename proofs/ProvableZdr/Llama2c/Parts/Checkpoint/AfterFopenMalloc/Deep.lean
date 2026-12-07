import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.FopenFrame

/-! # The deep stack band across a non-null checkpoint `fopen` (for `afterFopenSentinels`)

`FopenRegionFrame` keeps the bytes at and above `sp0 - 48`. Main's two sentinel
bytes lie much deeper, at `sp0 - 1705` and `sp0 - 1193`. `Deep` keeps the band
`[sp0 - 1705, sp0 - 912)` along the same decomposition as
`FopenRegionFrame.ofFopenOpened`: every `fopen`/`__fdopen` stack store is above
`sp0 - 400`, and the FILE malloc's tight post (`FileMalloc.heap`, depth 720)
writes no stack byte below its scratch base `sp0 - 912`. -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.Deep

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.FileReader ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Mallocng

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

open ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.FopenFrame

/-- The deep band `[sp0 - 1705, sp0 - 912)`. -/
def Band (sp0 : BitVec 64) (x : Nat) : Prop := sp0.toNat - 1705 ≤ x ∧ x < sp0.toNat - 912

/-- Every byte of the deep band keeps its value. -/
structure Deep (sp0 : BitVec 64) (m m' : KernelData) : Prop where
  inj : AllInjective m'
  byte : ∀ a : BitVec 64, Band sp0 a.toNat → memByte m' a = memByte m a

theorem Deep.trans {sp0 m₀ m₁ m₂} (h1 : Deep sp0 m₀ m₁) (h2 : Deep sp0 m₁ m₂) : Deep sp0 m₀ m₂ :=
  ⟨h2.inj, fun a h => (h2.byte a h).trans (h1.byte a h)⟩

theorem Deep.ofSame {sp0 m m'} (hinj : AllInjective m)
    (hcs : m'.currentSpace? = m.currentSpace?) (hb : m'.backing = m.backing) : Deep sp0 m m' := by
  have hs : Memory.space m' = Memory.space m := congrArg (·.getD {}) hcs
  exact ⟨hinj.of_space hs, fun a _ => memByte_of_sameMem hcs hb a⟩

theorem Deep.ofTimers {sp0 m m'} (hinj : AllInjective m) (h : TimersExpired m m') : Deep sp0 m m' :=
  Deep.ofSame hinj (timers_currentSpace h) (timers_backing h)

theorem Deep.ofPhase {sp0 m m' tid} (hinj : AllInjective m) (h : PhaseChanged m m' tid)
    (cur : m.current = some tid) : Deep sp0 m m' :=
  Deep.ofSame hinj (phase_currentSpace h cur) (phase_backing h cur)

/-- The launch stack's foreign range covers the band. -/
theorem bandForeign {l ds0 H0} (cut : CutState l .checkpoint ds0 H0) :
    ∃ r ∈ (heapEnv l).foreign, r.1.toNat + 1705 ≤ (readerSp l ds0).toNat ∧
      (readerSp l ds0).toNat ≤ r.1.toNat + r.2 ∧ (readerSp l ds0).toNat ≤ Memory.userLimit := by
  have win : Window (atPrefix l ds0).external (reg (atPrefix l ds0) .rsp + 24 + 968) 32712 56 :=
    cut.extra.locals.heap.window
  obtain ⟨r, member, lower, upper⟩ := cut.extra.locals.layout.stackForeign
  change r.1.toNat ≤ (reg (atPrefix l ds0) .rsp + 24 + 968 - BitVec.ofNat 64 32712).toNat at lower
  change (reg (atPrefix l ds0) .rsp + 24 + 968 - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤
    r.1.toNat + r.2 at upper
  rw [win.base] at lower upper
  have hsp := readerSp_eq_top_sub cut
  have hlow := win.low
  have hhigh := win.high
  exact ⟨r, member, by omega, by omega, by omega⟩

/-- A `KeptBytes` step keeps the band when every write starts at or above
    `sp0 - 912`, ends below the stack floor `0x419000`, or misses every foreign range. -/
theorem Deep.ofKeptBytes {l ds0 H0 m m' W}
    (cut : CutState l .checkpoint ds0 H0)
    (hinj : AllInjective m)
    (fr : KeptBytes m m' W)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧
      ((readerSp l ds0).toNat - 912 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ 0x419000 ∨
       ∀ r ∈ (heapEnv l).foreign, NumDisjoint r w)) :
    Deep (readerSp l ds0) m m' := by
  have hsp : Memory.space m' = Memory.space m := fr.space
  have hfl := readerSp_floor_of_cut cut
  obtain ⟨r, hr, rlo, rhi, hlimSp⟩ := bandForeign cut
  refine ⟨hinj.of_space hsp, fun a ha => ?_⟩
  obtain ⟨alo, ahi⟩ := ha
  have hdisj : ∀ w ∈ W, a.toNat + 1 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ a.toNat := by
    intro w hw
    rcases (hW w hw).2 with hlo | hhi | hfor
    · left; omega
    · right; omega
    · have hd := hfor r hr
      change r.1.toNat + r.2 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ r.1.toNat at hd
      omega
  exact fr.bytes a (by omega) (fun w hw => hinj.apart (by omega) (hW w hw).1 (hdisj w hw))

/-- The tight (depth 720) malloc post keeps the band when its scratch base is at
    or above `sp0 - 912`. -/
theorem Deep.ofHeapPost {l ds0 H0 c o H' req}
    (cut : CutState l .checkpoint ds0 H0)
    (hE : c.E = heapEnv l) (hOld : HeapWF c.E c.H) (hTp : c.tp = 0x418078)
    (hp : HeapPost c o H' 720 req)
    (hScr : (readerSp l ds0).toNat - 912 ≤ (scratchBase c 720).toNat) :
    Deep (readerSp l ds0) c.call.mem o.store := by
  have hfl := readerSp_floor_of_cut cut
  obtain ⟨r, hr, rlo, rhi, hlimSp⟩ := bandForeign cut
  have offOf {x : Nat} (hlo : r.1.toNat ≤ x) (hhi : x < r.1.toNat + r.2) : OffHeap c.H H' x := by
    intro reg hreg ⟨rlo', rhi'⟩
    have hdisj : NumDisjoint reg.range r := by
      rcases List.mem_append.mp hreg with hm | hm
      · exact hOld.regionsForeign reg hm r (hE ▸ hr)
      · exact hp.inv.1.regionsForeign reg hm r (hE ▸ hr)
    change reg.base.toNat + reg.len ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ reg.base.toNat at hdisj
    omega
  refine ⟨hp.inj, fun a ha => ?_⟩
  obtain ⟨alo, ahi⟩ := ha
  apply hp.frame.bytes a (by omega) (offOf (by omega) (by omega))
  intro w hw
  simp only [ownWrites, scratch, hTp, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · have : ctxAddr.toNat + ctxSize ≤ 0x419000 := by decide
    dsimp only; omega
  · have : (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ 0x419000 := by decide
    dsimp only; omega
  · dsimp only; omega

theorem requestSpills_deep {l ds0 H0} (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    {c : Call} (hrsp : c.rsp = readerSp l ds0 - 96) :
    ∀ w ∈ StackWords.ranges c (OpenEntry.requestSpills c),
      w.1.toNat + w.2 ≤ Memory.userLimit ∧ (readerSp l ds0).toNat - 912 ≤ w.1.toNat := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  intro w hw
  obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hw
  have hrange : 1 ≤ i.val ∧ i.val ≤ 14 := by
    simp only [OpenEntry.requestSpills, OpenEntry.widen, OpenEntry.callSpills, OpenEntry.searched,
      OpenEntry.spills, OpenEntry.pushed, OpenEntry.flagsSpills, Fmode.stores,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
      List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ⟨⟨j, _⟩, hj, hEq, _⟩ | ⟨⟨j, _⟩, hj, hEq, _⟩
    · have : i.val = j.val := by rw [← hEq]; unfold ModeSearch.deeper; simp
      rw [this]
      rcases hj with (((⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) | ⟨rfl, _⟩ <;> decide
    · have : i.val = 6 + j.val := by rw [← hEq]; unfold ModeSearch.deeper; simp
      rw [this]
      rcases hj with ((((⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) <;> decide
  have haddr : StackWords.slot c i = readerSp l ds0 - BitVec.ofNat 64 (96 + 8 * i.val) := by
    unfold StackWords.slot; rw [hrsp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  have hnat : (StackWords.slot c i).toNat = (readerSp l ds0).toNat - (96 + 8 * i.val) := by
    rw [haddr, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hnat]
  omega

theorem Deep.ofTimerReply {l ds0 H0 a tid e raw m}
    (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (hrsp : a.caller.rsp = readerSp l ds0 - 96)
    (hinj : AllInjective a.caller.mem)
    (rep : Fopen.TimerReply a tid e raw m) :
    Deep (readerSp l ds0) a.caller.mem m := by
  have frIn : KeptBytes a.caller.mem (Fopen.input a.caller) (StackWords.ranges a.caller (OpenEntry.requestSpills a.caller)) :=
    StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  have f0 : Deep (readerSp l ds0) a.caller.mem (Fopen.input a.caller) :=
    Deep.ofKeptBytes cut hinj frIn (fun w hw =>
      let ⟨h1, h2⟩ := requestSpills_deep cut htop hrsp w hw; ⟨h1, .inl h2⟩)
  obtain ⟨start, exp, ph1⟩ := rep.before
  obtain ⟨k, ret, ph2⟩ := rep.result
  have f1 := f0.trans (Deep.ofTimers f0.inj exp)
  have f2 := f1.trans (Deep.ofPhase f1.inj ph1 (ph1.current.symm.trans rep.current))
  obtain ⟨_, hcs, hb, hc⟩ := openReturned_same ret
  have f3 := f2.trans (Deep.ofSame f2.inj hcs hb)
  exact f3.trans (Deep.ofPhase f3.inj ph2 (hc.trans rep.current))

theorem callSpills_deep {l ds0 H0} (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    {c : Call} (hrsp : c.rsp = readerSp l ds0 - 144) :
    ∀ w ∈ Fdopen.prefixRanges c,
      w.1.toNat + w.2 ≤ Memory.userLimit ∧ (readerSp l ds0).toNat - 912 ≤ w.1.toNat := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  intro w hw
  obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hw
  have hrange : 1 ≤ i.val ∧ i.val ≤ 9 := by
    simp only [OpenEntry.callSpills, OpenEntry.searched, OpenEntry.spills, OpenEntry.pushed,
      ↓reduceIte, Prod.mk.injEq,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (((⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
      (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) | ⟨rfl, _⟩ <;> decide
  have haddr : StackWords.slot c i = readerSp l ds0 - BitVec.ofNat 64 (144 + 8 * i.val) := by
    unfold StackWords.slot; rw [hrsp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  have hnat : (StackWords.slot c i).toNat = (readerSp l ds0).toNat - (144 + 8 * i.val) := by
    rw [haddr, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hnat]
  omega

theorem slot_sub' (c : Call) {n : Nat} (i : Fin (n + 1)) {sp : BitVec 64} {k m : Nat}
    (hc : c.rsp = sp - BitVec.ofNat 64 k) (hm : k + 8 * i.val = m := by decide) :
    StackWords.slot c i = sp - BitVec.ofNat 64 m := by
  unfold StackWords.slot; rw [hc, BitVec.sub_sub, ← BitVec.ofNat_add, hm]

/-- The band from `a.caller.mem` to the FILE malloc's entry store. -/
theorem Deep.toMallocEntry {l ds0 H0 a tid e m v inner}
    (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (hrsp : a.caller.rsp = readerSp l ds0 - 96)
    (hinj : AllInjective a.caller.mem)
    (rep : Fopen.TimerReply a tid e (Fopen.fd a.token) m)
    (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    Deep (readerSp l ds0) a.caller.mem (OpenEntry.callMem inner true) := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have fRep := Deep.ofTimerReply cut htop hrsp hinj rep
  have hnat144 : (readerSp l ds0 - 144).toNat = (readerSp l ds0).toNat - 144 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 144 ≤ (readerSp l ds0).toNat; omega))]; rfl
  have fChild : Deep (readerSp l ds0) m inner.mem := by
    apply Deep.ofKeptBytes cut fRep.inj child.frame
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · have heq : Llama2c.word v 4 - 8 = readerSp l ds0 - 144 := by
        rw [saved.sp, slot_sub' a.caller 5 hrsp (m := 136)]; bv_omega
      dsimp only
      rw [heq, hnat144]; exact ⟨by omega, .inl (by omega)⟩
    · obtain rfl := List.mem_singleton.mp hw'
      have heq : StackWords.slot a.caller (6 : Fin 15) = readerSp l ds0 - 144 :=
        slot_sub' a.caller (6 : Fin 15) hrsp (m := 144)
      dsimp only
      rw [heq, hnat144]; exact ⟨by omega, .inl (by omega)⟩
  have hInnerRsp : inner.rsp = readerSp l ds0 - 144 :=
    child.sp.trans (slot_sub' a.caller 6 hrsp (m := 144))
  have fPref : Deep (readerSp l ds0) inner.mem (OpenEntry.callMem inner true) :=
    Deep.ofKeptBytes cut fChild.inj (Fdopen.prefixFrame inner) (fun w hw =>
      let ⟨h1, h2⟩ := callSpills_deep cut htop hInnerRsp w hw; ⟨h1, .inl h2⟩)
  exact (fRep.trans fChild).trans fPref

/-- The band across a non-null checkpoint `fopen`, from the caller's store to
    the output store, using the FILE malloc's tight post. -/
theorem Deep.ofFopenOpened {l ds0 H0} {p : FileMalloc l} {nom : Fdopen.Out} {o : Fopen.Out}
    (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (hE : p.a.E = heapEnv l) (hOld : HeapWF p.a.E p.a.H) (hTp : p.a.tp = 0x418078)
    (hrsp : p.a.caller.rsp = readerSp l ds0 - 96)
    (hOld0 : p.a.old = 0)
    (hinj : AllInjective p.a.caller.mem)
    (hfin : Fdopen.Finished (p.a.wrap p.inner) p.mid p.J nom)
    (hexp : TimersExpired nom.store o.store) :
    Deep (readerSp l ds0) p.a.caller.mem o.store := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have fToM := Deep.toMallocEntry cut htop hrsp hinj p.opened p.saved p.child
  have hInnerRsp : p.inner.rsp = readerSp l ds0 - 144 :=
    p.child.sp.trans (slot_sub' p.a.caller 6 hrsp (m := 144))
  have hcallRsp : ((p.a.wrap p.inner).heap p.args).call.rsp = readerSp l ds0 - 192 :=
    p.live.stack.trans (slot_sub' p.inner 6 hInnerRsp (m := 192))
  have hscrBase : scratchBase ((p.a.wrap p.inner).heap p.args) 720 = readerSp l ds0 - 912 := by
    unfold scratchBase; rw [hcallRsp]; bv_omega
  have hscrNat : (scratchBase ((p.a.wrap p.inner).heap p.args) 720).toNat = (readerSp l ds0).toNat - 912 := by
    rw [hscrBase, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 912 ≤ (readerSp l ds0).toNat; omega))]; rfl
  have fHeap : Deep (readerSp l ds0) (OpenEntry.callMem p.inner true) p.mid.store :=
    Deep.ofHeapPost cut hE hOld hTp p.heap (Nat.le_of_eq hscrNat.symm)
  have hmidSp : Llama2c.word p.mid.values 4 = readerSp l ds0 - 184 := by
    rw [p.heap.returns.2.1, hcallRsp]; bv_omega
  have hchildSlot : Fdopen.childSlot p.inner = readerSp l ds0 - 192 :=
    slot_sub' p.inner 6 hInnerRsp (m := 192)
  have hown : (Llama2c.word nom.values 0, allocationBytes) ∈ p.J.allocs := hfin.owned
  have hinvP : HeapInv (heapEnv l) p.mid.store p.J := by
    have hi : HeapInv p.a.E p.mid.store p.J := p.heap.inv
    rwa [hE] at hi
  have hfpLim : (Llama2c.word nom.values 0).toNat + allocationBytes ≤ Memory.userLimit :=
    (FileHeap.allocationAccess hinvP hown).1.1
  have hfpFor : ∀ r ∈ (heapEnv l).foreign, NumDisjoint r (Llama2c.word nom.values 0, allocationBytes) := by
    intro r hr
    exact (alloc_foreign hinvP hown ⟨r, hr, Nat.le_refl _, Nat.le_refl _⟩).symm
  obtain ⟨ws, frFin, hws⟩ := hfin.frame
  have fFin : Deep (readerSp l ds0) p.mid.store nom.store := by
    apply Deep.ofKeptBytes cut p.heap.inj frFin
    intro w hw
    have stackSlot {k : Nat} (hlo : 184 ≤ k) (hhi : k ≤ 400) :
        (readerSp l ds0 - BitVec.ofNat 64 k).toNat + 8 ≤ Memory.userLimit ∧
        (readerSp l ds0).toNat - 912 ≤ (readerSp l ds0 - BitVec.ofNat 64 k).toNat := by
      have hn : (readerSp l ds0 - BitVec.ofNat 64 k).toNat = (readerSp l ds0).toNat - k := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hn]; omega
    rcases hws w hw with (rfl | ⟨j, rfl⟩) | hins
    · refine ⟨by dsimp only; change _ + 232 ≤ Memory.userLimit; change _ + 1264 ≤ Memory.userLimit at hfpLim; omega,
        .inr (.inr (fun r hr =>
          NumDisjoint.within (x := r) (r := r) (y := (Llama2c.word nom.values 0, 232))
            (s := (Llama2c.word nom.values 0, allocationBytes))
            ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨Nat.le_refl _, by dsimp only; change _ + 232 ≤ _ + 1264; omega⟩
            (hfpFor r hr)))⟩
    · have heq : StackWords.slot ⟨p.mid.values, p.mid.store⟩ j =
          readerSp l ds0 - BitVec.ofNat 64 (184 + 8 * j.val) := by
        unfold StackWords.slot Call.rsp; rw [hmidSp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
      have ⟨h1, h2⟩ := stackSlot (k := 184 + 8 * j.val) (by omega) (by have := j.isLt; omega)
      rw [heq]; exact ⟨h1, .inl h2⟩
    · simp only [Fdopen.insertRanges, hOld0, ite_true, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false, hchildSlot] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl
      · have ⟨h1, h2⟩ := stackSlot (k := 192) (by decide) (by decide)
        exact ⟨h1, .inl h2⟩
      · have heq : readerSp l ds0 - 192 - 8 = readerSp l ds0 - BitVec.ofNat 64 200 := by bv_omega
        have ⟨h1, h2⟩ := stackSlot (k := 200) (by decide) (by decide)
        rw [heq]; exact ⟨h1, .inl h2⟩
      · have heq : readerSp l ds0 - 192 - 16 = readerSp l ds0 - BitVec.ofNat 64 208 := by bv_omega
        have ⟨h1, h2⟩ := stackSlot (k := 208) (by decide) (by decide)
        rw [heq]; exact ⟨h1, .inl h2⟩
      · have heq : readerSp l ds0 - 192 - 32 = readerSp l ds0 - BitVec.ofNat 64 224 := by bv_omega
        have ⟨h1, h2⟩ := stackSlot (k := 224) (by decide) (by decide)
        rw [heq]; exact ⟨h1, .inl h2⟩
      · exact ⟨by decide, .inr (.inl (by decide))⟩
      · have haddr : (Llama2c.word nom.values 0 + 112).toNat = (Llama2c.word nom.values 0).toNat + 112 :=
          toNat_add_ofNat hfpLim (i := 112) (by decide)
        refine ⟨by dsimp only; rw [haddr]; change _ + 1264 ≤ _ at hfpLim; omega,
          .inr (.inr (fun r hr =>
            NumDisjoint.within (x := r) (r := r) (y := (Llama2c.word nom.values 0 + 112, 8))
              (s := (Llama2c.word nom.values 0, allocationBytes))
              ⟨Nat.le_refl _, Nat.le_refl _⟩
              ⟨by dsimp only; rw [haddr]; omega, by dsimp only; change (Llama2c.word nom.values 0 + 112).toNat + 8 ≤ (Llama2c.word nom.values 0).toNat + 1264; rw [haddr]; omega⟩
              (hfpFor r hr)))⟩
  exact ((fToM.trans fHeap).trans fFin).trans (Deep.ofTimers fFin.inj hexp)

/-- Loads inside the band keep their value. -/
theorem Deep.load {sp0 m m'} (h : Deep sp0 m m') {a : BitVec 64} {bits : Nat}
    (hlim : a.toNat + bits / 8 ≤ Memory.userLimit)
    (hband : ∀ i < bits / 8, Band sp0 (a.toNat + i)) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr
  intro i hi
  have e := toNat_add_ofNat hlim hi
  exact h.byte (a + BitVec.ofNat 64 i) (e ▸ hband i hi)

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.Deep
