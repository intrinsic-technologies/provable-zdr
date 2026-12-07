import ProvableZdr.Llama2c.Calls.AfterMalloc

/-!
# `Fdopen.Ready.room` at `fopen`'s `__fdopen`, for an empty FILE list

`FopenStatics a below above`: the image facts a caller of `fopen(path, "rb")` supplies besides
`FopenCaller`: the globals `__fdopen` reads or writes on its success path (`fdopenGlobals`: libc's
thread flag, the constant read callback, the FILE-list head, the need-lock flag and the list lock)
outside the window and in the keep list, the `"rb"` literals in the keep list, the list head
foreign to the heap and writable, the code foreign to the heap, and their values (the list empty).

`FopenCaller.room` gives `Fdopen.SuccessRoom inner p 0 ⟨o.values, o.store⟩` at the return of
`__fdopen`'s `malloc` (`b.rsp = c.rsp − 88`). Every `Apart` is numeric under `AllInjective`
(`numApart`): window offsets from `c.rsp`, the globals outside the window, and the new allocation
disjoint from the window (foreign) and from every kept range (`keepAlloc`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

/-- The globals `__fdopen` touches on its success path. -/
abbrev fdopenGlobals : List Range :=
  [(Fdopen.threaded, 1), (Fdopen.readPtr, 8), (ListAdd.head, 8), (ListAdd.need, 1), (ListAdd.lock, 4)]

structure FopenStatics (a : Fopen.Context) (below above : Nat) : Prop where
  instructions : ∀ x ∈ a.E.code, FileHeap.Foreign a.E x.1 1
  out : ∀ x ∈ fdopenGlobals, Outside a.caller.rsp below above x.1 x.2
  keepTable : (ModeSearch.allowed, 8) ∈ a.keep
  keepMode : (OpenEntry.mode a.caller, 10) ∈ a.keep
  keepGlobal : ∀ x ∈ fdopenGlobals, x ∈ a.keep
  headForeign : FileHeap.Foreign a.E ListAdd.head 8
  headWrite : Writable code a.caller.mem ListAdd.head 8
  single : memLoad a.caller.mem Fdopen.threaded 8 = 0
  reader : memLoad a.caller.mem Fdopen.readPtr 64 = 0x40ef2c
  empty : memLoad a.caller.mem ListAdd.head 64 = 0
  need : memLoad a.caller.mem ListAdd.need 8 = 0
  lock : memLoad a.caller.mem ListAdd.lock 32 = 0

/-- Numeric disjointness below the user limit is `Apart` under `AllInjective`. -/
theorem numApart {m : KernelData} (inj : AllInjective m) {x y : BitVec 64} {n l : Nat}
    (hx : x.toNat + n ≤ Memory.userLimit) (hy : y.toNat + l ≤ Memory.userLimit)
    (d : x.toNat + n ≤ y.toNat ∨ y.toNat + l ≤ x.toNat) : Apart m x n y l :=
  inj.apart hx hy d

/-- A live allocation after a heap call is numerically disjoint from every kept range. -/
theorem keepAlloc {hc : HeapCall} {o : CFG.Output Value KernelData Reg.count} {H' : HeapState}
    (post : HeapPost hc o H') {x : Range} (hx : x ∈ H'.allocs) {k : Range} (hk : k ∈ hc.keep) :
    NumDisjoint x k := by
  obtain ⟨r, hr, -, lo, hi⟩ := post.inv.1.allocsGroup x hx
  have d := (post.keepAfter k hk).1 r hr
  unfold NumDisjoint at d ⊢
  change k.1.toNat + k.2 ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ k.1.toNat at d
  omega

variable {a : Fopen.Context} {below above : Nat}

/-- The caller's memory agrees with `__fdopen`'s `malloc` entry memory outside the window. -/
theorem mallocAgree (w : Window a.caller.mem a.caller.rsp below above) (hb : 128 ≤ below) (top : 8 ≤ above)
    {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    Agree a.caller.mem (OpenEntry.callMem inner true) a.caller.rsp below above := by
  have g := fdopenAgree w (by omega) top cur r saved child
  have fr := save_kept inner (OpenEntry.callSpills inner true) inner.mem
  refine g.trans (Agree.of_kept (g.window w) fr ?_)
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  have := y.1.isLt
  refine ⟨48 + 8 * y.1.val, by omega, by dsimp only; omega, ?_⟩
  change inner.rsp - _ = _; rw [child.sp]
  show a.caller.rsp - BitVec.ofNat 64 (8 * 6) - _ = _
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

/-- The toNat of a valid list cell, from the caller's RSP `R` and the FILE `P`. -/
def cellNat (R P : Nat) : ListAdd.Cell → Nat
  | .ret => R - 96 | .bx => R - 104 | .link => R - 112 | .inner => R - 128
  | .head => 0x4177c0 | .next => P + 112 | .prev => 0

/-- The list cells are pairwise numerically disjoint. -/
theorem cellsDisjoint {R P : Nat} (hR : 128 ≤ R) (pw : P + 1264 ≤ R - 128 ∨ R ≤ P)
    (ph : P + 1264 ≤ 0x4177c0 ∨ 0x4177c8 ≤ P) (hw : 0x4177c8 ≤ R - 128 ∨ R ≤ 0x4177c0)
    (i j : ListAdd.Cell) (hi : i ≠ .prev) (hj : j ≠ .prev) (ne : i ≠ j) :
    cellNat R P i + 8 ≤ cellNat R P j ∨ cellNat R P j + 8 ≤ cellNat R P i := by
  cases i <;> cases j <;> dsimp only [cellNat] <;> first | omega | exact absurd rfl ne | exact absurd rfl hi | exact absurd rfl hj

/-- A range away from the four stack cells, the list head and the FILE's `next` field. -/
theorem cellAway {R P x len : Nat} (hR : 128 ≤ R) (dw : x + len ≤ R - 128 ∨ R - 88 ≤ x)
    (dh : x + len ≤ 0x4177c0 ∨ 0x4177c8 ≤ x) (dp : x + len ≤ P + 112 ∨ P + 120 ≤ x)
    (i : ListAdd.Cell) (hi : i ≠ .prev) :
    x + len ≤ cellNat R P i ∨ cellNat R P i + 8 ≤ x := by
  cases i <;> dsimp only [cellNat] <;> first | omega | exact absurd rfl hi

/-- The FILE header is away from every cell but its own `next` field. -/
theorem fileAway {R P : Nat} (hR : 128 ≤ R) (pw : P + 1264 ≤ R - 128 ∨ R ≤ P)
    (ph : P + 1264 ≤ 0x4177c0 ∨ 0x4177c8 ≤ P) (i : ListAdd.Cell) (hn : i ≠ .next) (hi : i ≠ .prev) :
    P + 232 ≤ cellNat R P i ∨ cellNat R P i + 8 ≤ P := by
  cases i <;> dsimp only [cellNat] <;> first | omega | exact absurd rfl hi | exact absurd rfl hn

namespace FopenCaller

set_option maxHeartbeats 1000000 in
/-- **`Fdopen.Ready.room`** for an empty FILE list. -/
theorem room (h : FopenCaller a below above) (s : FopenStatics a below above) (old : a.old = 0)
    {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    ∀ w, OpenEntry.Live inner true w → ∀ o H', HeapPost ((a.wrap inner).heap w) o H' →
      ∀ p, word o.values 0 = p → FileHeap.Storage o.store p → FileHeap.owns H' o.store p allocationBytes →
      H'.allocs = (p, allocationBytes) :: a.H.allocs → Fdopen.Footer inner o.store →
      Fdopen.SuccessRoom inner p a.old ⟨o.values, o.store⟩ := by
  intro w live o H' post p _ st _ allocs foot
  rw [old]
  have W := h.window
  have deep := h.deep
  have top := h.top
  have g := mallocAgree W (by omega) top cur r saved child
  have here := fdopenHere h.heap (by omega) top cur r saved child
  have wO : Window o.store a.caller.rsp below above :=
    windowAfter post here.inv h.codeEq s.instructions (g.window W) h.foreign
  have inj := post.inj
  -- numeric facts
  have low := W.low
  have high := W.high
  have base := W.base
  have own : (p, allocationBytes) ∈ H'.allocs := by rw [allocs]; exact List.mem_cons_self
  have pLow : p.toNat + 1264 ≤ Memory.userLimit := (FileHeap.allocationAccess post.inv own).1.1
  have pWin : p.toNat + 1264 ≤ a.caller.rsp.toNat - below ∨ a.caller.rsp.toNat + above ≤ p.toNat := by
    have d := alloc_foreign post.inv own h.foreign
    unfold NumDisjoint at d; dsimp only at d; rw [base] at d
    have : allocationBytes = 1264 := rfl
    omega
  have pKeep {k : Range} (hk : k ∈ a.keep) : p.toNat + 1264 ≤ k.1.toNat ∨ k.1.toNat + k.2 ≤ p.toNat :=
    keepAlloc post own hk
  have kg (x) (hx : x ∈ fdopenGlobals) : x ∈ a.keep := s.keepGlobal x hx
  have pThr := pKeep (kg (Fdopen.threaded, 1) (by simp))
  have pRd := pKeep (kg (Fdopen.readPtr, 8) (by simp))
  have pHead := pKeep (kg (ListAdd.head, 8) (by simp))
  have pNeed := pKeep (kg (ListAdd.need, 1) (by simp))
  have pLock := pKeep (kg (ListAdd.lock, 4) (by simp))
  have pTab := pKeep s.keepTable
  have pMode := pKeep s.keepMode
  have oThr := s.out (Fdopen.threaded, 1) (by simp)
  have oRd := s.out (Fdopen.readPtr, 8) (by simp)
  have oHead := s.out (ListAdd.head, 8) (by simp)
  have oNeed := s.out (ListAdd.need, 1) (by simp)
  have oLock := s.out (ListAdd.lock, 4) (by simp)
  simp only [Outside] at oThr oRd oHead oNeed oLock
  dsimp only at pThr pRd pHead pNeed pLock pTab pMode oThr oRd oHead oNeed oLock
  have nThr : Fdopen.threaded.toNat = 0x417361 := rfl
  have nRd : Fdopen.readPtr.toNat = 0x416fd8 := rfl
  have nHead : ListAdd.head.toNat = 0x4177c0 := rfl
  have nNeed : ListAdd.need.toNat = 0x417363 := rfl
  have nLock : ListAdd.lock.toNat = 0x4177b8 := rfl
  rw [nThr] at pThr oThr; rw [nRd] at pRd oRd; rw [nHead] at pHead oHead
  rw [nNeed] at pNeed oNeed; rw [nLock] at pLock oLock
  have hR : 128 ≤ a.caller.rsp.toNat := by omega
  have pw : p.toNat + 1264 ≤ a.caller.rsp.toNat - 128 ∨ a.caller.rsp.toNat ≤ p.toNat := by omega
  have ph : p.toNat + 1264 ≤ 0x4177c0 ∨ 0x4177c8 ≤ p.toNat := by omega
  have hw : 0x4177c8 ≤ a.caller.rsp.toNat - 128 ∨ a.caller.rsp.toNat ≤ 0x4177c0 := by omega
  -- the frames
  have at_ {k : Nat} (hk : k ≤ below) : (a.caller.rsp - BitVec.ofNat 64 k).toNat = a.caller.rsp.toNat - k := W.at_ hk
  have isp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 48 := child.sp
  have bsp : word o.values 4 = a.caller.rsp - BitVec.ofNat 64 88 := by
    rw [post.returns.2.1]; change word w 4 + 8 = _
    rw [live.stack, Window.slot_eq inner isp]
    show a.caller.rsp - BitVec.ofNat 64 48 - BitVec.ofNat 64 48 + 8 = a.caller.rsp - BitVec.ofNat 64 88; bv_omega
  let b : Call := ⟨o.values, o.store⟩
  have slotB (i : Fdopen.StackSlot) : slot b i = a.caller.rsp - BitVec.ofNat 64 (88 + 8 * i.val) := by
    rw [Window.slot_eq b bsp, BitVec.sub_sub, ← BitVec.ofNat_add]
  have slotI {n : Nat} (i : Fin (n+1)) : slot inner i = a.caller.rsp - BitVec.ofNat 64 (48 + 8 * i.val) := by
    rw [Window.slot_eq inner isp, BitVec.sub_sub, ← BitVec.ofNat_add]
  have nB (i : Fdopen.StackSlot) : (slot b i).toNat = a.caller.rsp.toNat - (88 + 8 * i.val) := by
    rw [slotB]; exact at_ (by have := i.isLt; omega)
  have nI {n : Nat} (i : Fin (n+1)) (hi : i.val ≤ 3) : (slot inner i).toNat = a.caller.rsp.toNat - (48 + 8 * i.val) := by
    rw [slotI]; exact at_ (by omega)
  have cs : Fdopen.childSlot inner = a.caller.rsp - BitVec.ofNat 64 96 := by
    show slot inner (6 : Fdopen.Slot) = _; rw [slotI]; rfl
  have cellEq : ∀ i : ListAdd.Cell, i ≠ .head → i ≠ .next → i ≠ .prev →
      ∃ k, 96 ≤ k ∧ k ≤ 128 ∧ Fdopen.cellAddr inner p 0 i = a.caller.rsp - BitVec.ofNat 64 k ∧
        cellNat a.caller.rsp.toNat p.toNat i = a.caller.rsp.toNat - k := by
    intro i h1 h2 h3
    cases i
    · exact ⟨96, by omega, by omega, cs, rfl⟩
    · exact ⟨104, by omega, by omega, by simp only [Fdopen.cellAddr]; rw [cs]; bv_omega, rfl⟩
    · exact ⟨112, by omega, by omega, by simp only [Fdopen.cellAddr]; rw [cs]; bv_omega, rfl⟩
    · exact ⟨128, by omega, by omega, by simp only [Fdopen.cellAddr]; rw [cs]; bv_omega, rfl⟩
    all_goals contradiction
  have nCell (i : ListAdd.Cell) (vi : i.Valid 0) :
      (Fdopen.cellAddr inner p 0 i).toNat = cellNat a.caller.rsp.toNat p.toNat i := by
    by_cases eh : i = .head
    · subst eh; rfl
    by_cases en : i = .next
    · subst en; exact toNat_add_ofNat (n := 1264) pLow (by decide)
    by_cases ep : i = .prev
    · subst ep; exact absurd rfl (vi rfl)
    obtain ⟨k, k1, k2, e, n⟩ := cellEq i eh en ep
    rw [e, n]; exact at_ (by omega)
  have bCell (i : ListAdd.Cell) (vi : i.Valid 0) :
      cellNat a.caller.rsp.toNat p.toNat i + 8 ≤ Memory.userLimit := by
    cases i
    all_goals dsimp only [cellNat]
    all_goals omega
  -- an `Allowed` write of `b` against a numerically separate range
  have allowedApart {x : BitVec 64} {len : Nat} (hx : x.toNat + len ≤ Memory.userLimit)
      (dp : x.toNat + len ≤ p.toNat ∨ p.toNat + 1264 ≤ x.toNat)
      (ds : x.toNat + len ≤ a.caller.rsp.toNat - 128 ∨ a.caller.rsp.toNat - 80 ≤ x.toNat) :
      ∀ y, Fdopen.Allowed b p y → Apart o.store x len y.1 y.2 := by
    intro y hy
    rcases hy with rfl | ⟨i, rfl⟩
    · show Apart o.store x len p 232
      exact numApart inj hx (by omega) (by omega)
    · show Apart o.store x len (slot b i) 8
      have := i.isLt
      have := nB i
      exact numApart inj hx (by omega) (by omega)
  -- loads of kept ranges
  have kLoad {x : BitVec 64} {len n : Nat} (hk : (x, len) ∈ a.keep) (hn : n / 8 ≤ len)
      (out : Outside a.caller.rsp below above x (n / 8)) :
      memLoad o.store x n = memLoad a.caller.mem x n :=
    (keptLoad post hk hn).trans (g.load x n out)
  have kRead {x : BitVec 64} {len : Nat} (hk : (x, len) ∈ a.keep) : Readable o.store x len :=
    (post.keepAfter _ hk).2
  have outG {x : BitVec 64} {len n : Nat} (o : Outside a.caller.rsp below above x len) (hn : n ≤ len) :
      Outside a.caller.rsp below above x n := ⟨by have := o.1; omega, by rcases o.2 with h | h <;> omega⟩
  -- literals at the return
  have modeEq : OpenEntry.mode inner = OpenEntry.mode a.caller := child.ptr
  have lit : ModeSearch.Literals o.store (OpenEntry.mode inner) := by
    rw [modeEq]
    have l := h.lit
    have str := h.str
    have tab := h.table
    have at_ (i : Nat) (hi : i < 10) :
        memLoad o.store (OpenEntry.mode a.caller + BitVec.ofNat 64 i) 8 =
          memLoad a.caller.mem (OpenEntry.mode a.caller + BitVec.ofNat 64 i) 8 := by
      have e := toNat_add_ofNat str.1 hi
      have cov : FileHeap.Covered a.keep (OpenEntry.mode a.caller + BitVec.ofNat 64 i) 1 :=
        ⟨_, 10, i, s.keepMode, rfl, by omega⟩
      refine (coveredLoad post cov (by decide)).trans (g.load _ _ ⟨?_, ?_⟩)
      · rw [e]; have := str.1; omega
      · rw [e]; rcases str.2 with o | o <;> omega
    have m0 := at_ 0 (by decide); simp only [BitVec.add_zero] at m0
    exact ⟨kRead s.keepTable, (kLoad s.keepTable (by decide) (outG tab (by decide))).trans l.tableHead,
      kRead s.keepMode, m0.trans l.readMode, (at_ 1 (by decide)).trans l.binary,
      (at_ 2 (by decide)).trans l.nul⟩
  have tabN := h.table
  have strN := h.str
  simp only [Outside] at tabN strN
  have hdr : Fdopen.HeaderRoom inner p b := by
    refine ⟨?_, st, fun i => ?_, ?_, ?_, ?_, kRead (kg (Fdopen.threaded, 1) (by simp)), ?_, kRead (kg (Fdopen.readPtr, 8) (by simp)), ?_⟩
    · have wL := wO.lower (d := 88) (by omega)
      exact layout wL b bsp rfl (by omega) (by omega) lit (h.table.lower (by omega) low)
        ((modeEq ▸ h.str).lower (by omega) low)
    · show Apart o.store p 232 (slot b i) 8
      have := i.isLt; have := nB i
      have := tabN.1
      exact numApart (m := o.store) (x := p) (y := slot b i) inj (by omega) (by omega) (by omega)
    · show Apart o.store ModeSearch.allowed 8 p 232
      exact numApart (m := o.store) (x := ModeSearch.allowed) (y := p) inj tabN.1 (by omega) (by omega)
    · show Apart o.store (OpenEntry.mode inner) 10 p 232
      rw [modeEq]
      exact numApart (m := o.store) (x := OpenEntry.mode a.caller) (y := p) inj strN.1 (by omega) (by omega)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact allowedApart (by rw [nThr]; omega) (by rw [nThr]; omega) (by rw [nThr]; omega)
      · exact allowedApart (by rw [nRd]; omega) (by rw [nRd]; omega) (by rw [nRd]; omega)
    · exact (kLoad (kg (Fdopen.threaded, 1) (by simp)) (by decide) (s.out (Fdopen.threaded, 1) (by simp))).trans s.single
    · exact (kLoad (kg (Fdopen.readPtr, 8) (by simp)) (by decide) (s.out (Fdopen.readPtr, 8) (by simp))).trans s.reader
  have headW : Writable code o.store ListAdd.head 8 := by
    have wrM : Writable a.E.code (OpenEntry.callMem inner true) ListAdd.head 8 := by
      rw [h.codeEq]; exact ⟨s.headWrite.1, Accessible.of_space' g.space s.headWrite.2.1,
        fun y hy => Apart.of_space' g.space (s.headWrite.2.2 y hy)⟩
    have x := FileHeap.foreignWritable (c := (a.wrap inner).heap w) here.inv post s.headForeign wrM s.instructions
    rw [h.codeEq] at x; exact x
  have cellApart (i : ListAdd.Cell) (vi : i.Valid 0) {x : BitVec 64} {len : Nat}
      (hx : x.toNat + len ≤ Memory.userLimit)
      (d : x.toNat + len ≤ cellNat a.caller.rsp.toNat p.toNat i ∨ cellNat a.caller.rsp.toNat p.toNat i + 8 ≤ x.toNat) :
      Apart o.store x len (Fdopen.cellAddr inner p 0 i) 8 :=
    numApart inj hx (by rw [nCell i vi]; exact bCell i vi) (by rw [nCell i vi]; exact d)
  refine ⟨hdr, ⟨fun i vi => ?_, fun i vi => ?_, fun i j vi vj ne => ?_, ?_, ⟨kRead (kg (ListAdd.need, 1) (by simp)), ?_⟩,
    ⟨kRead (kg (ListAdd.lock, 4) (by simp)), ?_⟩, fun i vi => ?_, fun i vi => ?_, fun i hi j vj => ?_⟩, foot,
    ?_, fun i hi y hy => ?_, fun i vi ne => ?_⟩
  · -- read
    by_cases eh : i = .head
    · subst eh; exact kRead (kg (ListAdd.head, 8) (by simp))
    by_cases en : i = .next
    · subst en; exact st.header.readAt 112 8 (by decide) (by decide)
    by_cases ep : i = .prev
    · subst ep; exact absurd rfl (vi rfl)
    obtain ⟨k, k1, k2, e, -⟩ := cellEq i eh en ep
    rw [e]; exact wO.readAt (by omega) (by omega)
  · -- write
    by_cases eh : i = .head
    · subst eh; exact headW
    by_cases en : i = .next
    · subst en; exact st.header.writeAt 112 8 (by decide) (by decide)
    by_cases ep : i = .prev
    · subst ep; exact absurd rfl (vi rfl)
    obtain ⟨k, k1, k2, e, -⟩ := cellEq i eh en ep
    rw [e]; exact wO.writeAt (by omega) (by omega)
  · -- apart
    have bi := bCell i vi
    refine cellApart j vj (by rw [nCell i vi]; exact bi) ?_
    rw [nCell i vi]
    exact cellsDisjoint hR pw ph hw i j (fun e => vi e rfl) (fun e => vj e rfl) ne
  · exact (kLoad (kg (ListAdd.head, 8) (by simp)) (by decide) (s.out (ListAdd.head, 8) (by simp))).trans s.empty
  · exact (kLoad (kg (ListAdd.need, 1) (by simp)) (by decide) (s.out (ListAdd.need, 1) (by simp))).trans s.need
  · exact (kLoad (kg (ListAdd.lock, 4) (by simp)) (by decide) (s.out (ListAdd.lock, 4) (by simp))).trans s.lock
  · refine cellApart i vi (by rw [nNeed]; omega) ?_
    rw [nNeed]; exact cellAway hR (by omega) (by omega) (by omega) i (fun e => vi e rfl)
  · refine cellApart i vi (by rw [nLock]; omega) ?_
    rw [nLock]; exact cellAway hR (by omega) (by omega) (by omega) i (fun e => vi e rfl)
  · have ni := nI i hi
    refine cellApart j vj (by rw [ni]; omega) ?_
    rw [ni]; exact cellAway hR (by omega) (by omega) (by omega) j (fun e => vj e rfl)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact allowedApart (by rw [nHead]; omega) (by rw [nHead]; omega) (by rw [nHead]; omega)
    · exact allowedApart (by rw [nNeed]; omega) (by rw [nNeed]; omega) (by rw [nNeed]; omega)
    · exact allowedApart (by rw [nLock]; omega) (by rw [nLock]; omega) (by rw [nLock]; omega)
  · have ni := nI i hi
    exact allowedApart (by rw [ni]; omega) (by rw [ni]; omega) (by rw [ni]; omega) y hy
  · exact cellApart i vi (by omega) (fileAway hR pw ph i ne (fun e => vi e rfl))

end FopenCaller

end ProvableZdr.Llama2c.Calls
