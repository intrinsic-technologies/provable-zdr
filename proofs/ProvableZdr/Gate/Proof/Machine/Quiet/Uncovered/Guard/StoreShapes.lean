import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Writable

/-! # Pointer-store shapes at the successor of an ordinary run

Every residue store (`Guard.storeResidue`, 312 PCs) is one `DataStorePre` store of `w` bytes through
a base or base-plus-index address mode `am`. Its guard is that `[am, am + w)` is writable
(`store_guard`). The census write kind of the store is `kindOf am w`; the PID-1 provenance table at
the successor (`RunAfter.table`) bounds every byte that kind may write by an object, and three
shapes put every such object in the gate BSS `[0x408000, 0x554728)`, which is writable at every
framed attempt state (`Facts.write`):

* `bssStore` (296 PCs): a pointer-store object (`Census.Prov.pointerStoreAt`) at the constant
  `0x44e040` or in the phase frame (`objWithin`), checked by `bssSite`.
* `callerStore` (12 PCs): a pointer-store object in the frame of the outstanding caller
  (`.argument 0 c .rsp`, `Dec::head`/`Dec::take` out-parameters). The caller's RSP is the top call
  slot plus 8: above the successor's RSP (`TopOk`, `topSpec pc = .offs _`) and at most
  `0x44e000` (`Linked`). Checked by `callerSite`.
* `sessionStore` (4 PCs, `0x403a81`–`0x403aaa`): the session block, whose table case pins RBX to
  the session object (`Census.Prov.sessionCase`). Checked by `sessionSite`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Census CallSetup

/-! ## A store's guard from a writable window -/

theorem store_guard {p : BitVec 64} {A : KernelState → BitVec 64} {w : Nat}
    {eff : KernelState → X86Proofs.Effect} {st : KernelState} (rip : st.RIP = p)
    (comps : (eff st).components.filter Component.isMem = [.mem (A st) w])
    (W : Writable Img.code st.external (A st) w) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (DataStorePre p A w)) eff st st.external :=
  ⟨(forAllInputs_dataStorePre rip).2 ⟨W.1, W.2.1⟩, (writesOk_store_iff comps).2 W.2.2⟩

/-! ## Address modes and census write kinds -/

theorem addr_congr {am : AddrMode} {s t : KernelState} (g : s.GPR = t.GPR) (next : BitVec 64) :
    am.addr s next = am.addr t next := by
  cases am with
  | base => simp [AddrMode.addr, AddrMode.reg64, Operand.read, g]
  | rip => rfl
  | sib b ix sc d | abs ix sc d =>
    cases ix <;> simp [AddrMode.addr, AddrMode.reg64, Operand.read, g]

/-- The census write kind of a `w`-byte store through `am`. -/
def kindOf (am : AddrMode) (w : Nat) : Option WriteCensus.WriteKind :=
  match am with
  | .base b d => some (.regDisp b.toFin d.value w)
  | .sib b none _ d => some (.regDisp b.toFin d.value w)
  | .sib b (some i) sc d => some (.regIdx b.toFin i.toFin sc.toNat d.value w)
  | _ => none

theorem reg64_gpr (b : BitVec 4) (s : KernelState) :
    AddrMode.reg64 b s = WriteCensus.gpr64 s b.toFin := by
  have lt := b.isLt
  simp only [AddrMode.reg64, Operand.read_reg64, WriteCensus.gpr64, Fin.getElem_fin, gprIndex]
  congr 1

theorem kindOf_may {am : AddrMode} {w : Nat} {wk : WriteCensus.WriteKind}
    (k : kindOf am w = some wk) (s : KernelState) (next : BitVec 64) {j : Nat} (hj : j < w) :
    wk.MayWrite s (am.addr s next + BitVec.ofNat 64 j).toNat := by
  cases am with
  | base b d =>
    simp only [kindOf, Option.some.injEq] at k
    subst k
    exact ⟨j, hj, by rw [AddrMode.addr, reg64_gpr]⟩
  | sib b ix sc d =>
    cases ix with
    | none =>
      simp only [kindOf, Option.some.injEq] at k
      subst k
      exact ⟨j, hj, by rw [AddrMode.addr, reg64_gpr]⟩
    | some i =>
      simp only [kindOf, Option.some.injEq] at k
      subst k
      exact ⟨j, hj, by rw [AddrMode.addr, reg64_gpr, reg64_gpr]⟩
  | rip => simp [kindOf] at k
  | abs => simp [kindOf] at k

/-- The window `[am, am + w)` at `s` from census bytes in `[lo, hi)`. -/
theorem store_window {am : AddrMode} {w lo hi : Nat} {wk : WriteCensus.WriteKind}
    (k : kindOf am w = some wk) (hw : 0 < w) (hlo : w ≤ lo) {s : KernelState} (next : BitVec 64)
    (may : ∀ byte, wk.MayWrite s byte → lo ≤ byte ∧ byte < hi) :
    lo ≤ (am.addr s next).toNat ∧ (am.addr s next).toNat + w ≤ hi :=
  window_of_bytes hw hlo fun _ hj => may _ (kindOf_may k s next hj)

/-! ## The shapes -/

section Shapes

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- A store at `p` whose window at `u` lies in the gate BSS is guarded at every framed attempt
state of the successor. -/
theorem bss_window (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs)
    {am : AddrMode} {L wd : Nat} {eff : KernelState → X86Proofs.Effect}
    (comps : ∀ st : KernelState, (eff st).components.filter Component.isMem =
      [.mem (am.addr st (p + BitVec.ofNat 64 L)) wd])
    (lo : 0x408000 ≤ (am.addr u (p + BitVec.ofNat 64 L)).toNat)
    (hi : (am.addr u (p + BitVec.ofNat 64 L)).toNat + wd ≤ 0x554728) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataStorePre p (fun st => am.addr st (p + BitVec.ofNat 64 L)) wd)) eff
      (attemptState t k.bits) (attemptState t k.bits).external := by
  refine store_guard (frame.rip.trans rip) (comps _) ?_
  have same : am.addr (attemptState t k.bits) (p + BitVec.ofNat 64 L) =
      am.addr u (p + BitVec.ofNat 64 L) := addr_congr (s := attemptState t k.bits) frame.gpr _
  rw [same]
  exact (r.facts frame k).write _ _ lo hi

/-- The pointer-store site at `pc` has the kind of `am`, `w` and only objects in the gate BSS. -/
def bssSite (am : AddrMode) (w pc : Nat) : Bool :=
  match kindOf am w, Census.Prov.pointerStoreAt pc with
  | some wk, some site => decide (site.kind = wk ∧ 0 < w ∧ w ≤ 0x408000) &&
      site.alternatives.all (fun alt => objWithin 0x408000 0x554728 alt.object)
  | _, _ => false

theorem bssSite_spec {am : AddrMode} {w pc : Nat} (ok : bssSite am w pc = true) :
    ∃ site, Census.Prov.pointerStoreAt pc = some site ∧ kindOf am w = some site.kind ∧
      0 < w ∧ w ≤ 0x408000 ∧
      site.alternatives.all (fun alt => objWithin 0x408000 0x554728 alt.object) = true := by
  unfold bssSite at ok
  split at ok
  next wk site hk hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨e, w0, wl⟩, all⟩ := ok
    exact ⟨site, hs, hk.trans (congrArg some e.symm), w0, wl, all⟩
  next => contradiction

/-- Shape B: a pointer store into an object at `0x44e040` or in the phase frame. -/
theorem bssStore (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs)
    {am : AddrMode} {L wd : Nat} {eff : KernelState → X86Proofs.Effect}
    (site : bssSite am wd p.toNat = true)
    (comps : ∀ st : KernelState, (eff st).components.filter Component.isMem =
      [.mem (am.addr st (p + BitVec.ofNat 64 L)) wd]) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataStorePre p (fun st => am.addr st (p + BitVec.ofNat 64 L)) wd)) eff
      (attemptState t k.bits) (attemptState t k.bits).external := by
  obtain ⟨site, found, kind, hw, hlo, inside⟩ := bssSite_spec site
  obtain ⟨alt, mem, cov, _⟩ := Census.Prov.pointerStore_of_table r.table
    (show Census.Prov.pointerStoreAt u.RIP.toNat = some site by rw [rip]; exact found)
  have may := covers_within cov (List.all_eq_true.mp inside alt mem)
  rw [LinuxUserProofs.VM.install_capture] at may
  obtain ⟨lo, hi⟩ := store_window kind hw hlo _ may
  exact bss_window r rip frame k comps lo hi

/-- The session block's store at `pc` has the census kind of `am` and `w`. -/
def sessionSite (am : AddrMode) (w pc : Nat) : Bool :=
  decide (pc ∈ Census.Prov.sessionStores ∧ kindOf am w = Census.Prov.sessionKind pc ∧
    0 < w ∧ w ≤ 0x408000 ∧ pc ≠ 0x401450 ∧ pc ≠ 0x401458) &&
    (Census.Prov.wrapperState pc).isNone && (Census.Prov.sessionKind pc).isSome

/-- Shape S: a store of the session block, through RBX at the session object. -/
theorem sessionStore (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs)
    {am : AddrMode} {L wd : Nat} {eff : KernelState → X86Proofs.Effect}
    (site : sessionSite am wd p.toNat = true)
    (comps : ∀ st : KernelState, (eff st).components.filter Component.isMem =
      [.mem (am.addr st (p + BitVec.ofNat 64 L)) wd]) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataStorePre p (fun st => am.addr st (p + BitVec.ofNat 64 L)) wd)) eff
      (attemptState t k.bits) (attemptState t k.bits).external := by
  simp only [sessionSite, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at site
  obtain ⟨⟨⟨stores, kind, hw, hlo, n1, n2⟩, noWrapper⟩, some⟩ := site
  obtain ⟨wk, wkEq⟩ := Option.isSome_iff_exists.mp some
  have block : p.toNat ∈ Census.Prov.sessionBlock := by
    simp only [Census.Prov.sessionStores, List.mem_cons, List.not_mem_nil, or_false] at stores
    simp only [Census.Prov.sessionBlock, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have cases : Census.Prov.casesAt p.toNat = [Census.Prov.sessionCaseAt p.toNat] := by
    simp [Census.Prov.casesAt, n1, n2, noWrapper, block]
  obtain ⟨c, hit, holds⟩ := Census.Prov.cases_of_table r.table
  change c ∈ Census.Prov.casesAt u.RIP.toNat at hit
  rw [rip, cases, List.mem_singleton] at hit
  subst hit
  have cov : Census.Prov.FixedObject.session.objectBound.Covers wk _ u _ :=
    holds.2.1 (wk, Census.Prov.FixedObject.session.objectBound) (by
      simp [Census.Prov.sessionCaseAt, Census.Prov.sessionCase, stores, wkEq])
  have may := covers_within cov (lo := 0x408000) (hi := 0x554728) (by decide)
  rw [LinuxUserProofs.VM.install_capture] at may
  obtain ⟨lo, hi⟩ := store_window (kind.trans wkEq) hw hlo _ may
  exact bss_window r rip frame k comps lo hi

/-- An object in the frame of the outstanding caller: `[RSP_caller + off, + cap)`, `off + cap` at
most `0x100`. -/
def callerObject (obj : Census.Prov.ObjectBound) : Bool :=
  match obj.start.base with
  | .argument 0 _ .rsp =>
    decide (0 ≤ obj.start.offset ∧ obj.start.offset + obj.capacity ≤ 0x100)
  | _ => false

/-- The pointer-store site at `pc` has the kind of `am`, `w`, only caller-frame objects, a live
top slot at `pc` and an RSP interval above `0x408000`. -/
def callerSite (am : AddrMode) (w pc : Nat) : Bool :=
  match kindOf am w, Census.Prov.pointerStoreAt pc, Sub.Pid1Stack.topSpec pc with
  | some wk, some site, .offs _ =>
    decide (site.kind = wk ∧ 0 < w ∧ w ≤ 0x408000 ∧
        0x408000 ≤ (Sub.Pid1Stack.rspIn pc).1) &&
      site.alternatives.all (fun alt => callerObject alt.object)
  | _, _, _ => false

theorem callerSite_spec {am : AddrMode} {w pc : Nat} (ok : callerSite am w pc = true) :
    ∃ site ds, Census.Prov.pointerStoreAt pc = some site ∧ kindOf am w = some site.kind ∧
      Sub.Pid1Stack.topSpec pc = .offs ds ∧ 0 < w ∧ w ≤ 0x408000 ∧
      0x408000 ≤ (Sub.Pid1Stack.rspIn pc).1 ∧
      site.alternatives.all (fun alt => callerObject alt.object) = true := by
  unfold callerSite at ok
  split at ok
  next wk site ds hk hs ht =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨e, w0, wl, rs⟩, all⟩ := ok
    exact ⟨site, ds, hs, hk.trans (congrArg some e.symm), ht, w0, wl, rs, all⟩
  next => contradiction

/-- The bytes of a caller-frame object lie in the gate BSS. -/
theorem caller_within (r : RunAfter h s w i u) {ds : List Nat}
    (top : Sub.Pid1Stack.topSpec u.RIP.toNat = .offs ds)
    (rs : 0x408000 ≤ (Sub.Pid1Stack.rspIn u.RIP.toNat).1)
    {obj : Census.Prov.ObjectBound} (ok : callerObject obj = true)
    {wk : WriteCensus.WriteKind} (cov : obj.Covers wk (h ++ [⟨s, .run i, u, []⟩]) u
      (Machine.ThreadContext.capture u)) :
    ∀ byte, wk.MayWrite u byte → 0x408000 ≤ byte ∧ byte < 0x554728 := by
  obtain ⟨a, ⟨b, den, eq⟩, _, inside⟩ := cov
  rcases obj with ⟨⟨base, off⟩, cap⟩
  simp only [callerObject] at ok
  split at ok
  next c hb =>
    simp only [decide_eq_true_eq] at ok
    obtain ⟨f, at0, _, bEq⟩ := den
    have chain := r.frames.2.2.1
    have rspB := Sub.Pid1Stack.rsp_in_of_selected r.frames.2.1 r.after
    have vis := chain.visible _ (Control.activeContext r.after.1 r.after.2)
    unfold Sub.Pid1Stack.TopOk at vis
    change Sub.Pid1Stack.TopAt (Sub.Pid1Stack.topSpec u.RIP.toNat) _ (u.regValue .rsp).toNat at vis
    rw [top] at vis
    obtain ⟨g, tail, cs, d, _, slotEq⟩ := vis
    rw [cs] at at0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at at0
    subst at0
    have bound := (Sub.Pid1Stack.linked_bounds (cs ▸ chain.linked) g List.mem_cons_self).2
    have slot : g.slot.toNat = (g.edge.before.regValue .rsp).toNat - 8 ∧
        8 ≤ (g.edge.before.regValue .rsp).toNat := by
      change (g.edge.before.regValue .rsp - 8).toNat = _ ∧ _
      by_cases low : 8 ≤ (g.edge.before.regValue .rsp).toNat
      · refine ⟨?_, low⟩
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using low)]
        simp
      · exfalso
        have e : (g.edge.before.regValue .rsp - 8).toNat =
            2^64 - 8 + (g.edge.before.regValue .rsp).toNat := by
          rw [BitVec.toNat_sub]; simp; omega
        change (g.edge.before.regValue .rsp - 8).toNat + 8 ≤ 0x44e000 at bound
        omega
    intro byte may
    have := inside byte may
    change g.slot.toNat + 8 ≤ 0x44e000 at bound
    dsimp only at eq this
    omega
  next => simp at ok

/-- Shape C: a pointer store into an out-parameter in the outstanding caller's frame. -/
theorem callerStore (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs)
    {am : AddrMode} {L wd : Nat} {eff : KernelState → X86Proofs.Effect}
    (site : callerSite am wd p.toNat = true)
    (comps : ∀ st : KernelState, (eff st).components.filter Component.isMem =
      [.mem (am.addr st (p + BitVec.ofNat 64 L)) wd]) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataStorePre p (fun st => am.addr st (p + BitVec.ofNat 64 L)) wd)) eff
      (attemptState t k.bits) (attemptState t k.bits).external := by
  obtain ⟨site, ds, found, kind, top, hw, hlo, rs, inside⟩ := callerSite_spec site
  obtain ⟨alt, mem, cov, _⟩ := Census.Prov.pointerStore_of_table r.table
    (show Census.Prov.pointerStoreAt u.RIP.toNat = some site by rw [rip]; exact found)
  rw [← rip] at top rs
  have may := caller_within r top rs (List.all_eq_true.mp inside alt mem)
    (by simpa only [LinuxUserProofs.VM.install_capture] using cov)
  obtain ⟨lo, hi⟩ := store_window kind hw hlo _ may
  exact bss_window r rip frame k comps lo hi

end Shapes

/-! ## Located store PCs -/

/-- Unfold a located block (all its parts): every `exec` at another address is vacuous; at the
residue PC rewrite its address to the literal. -/
syntax "store_ops" : tactic
macro_rules
  | `(tactic| store_ops) => `(tactic| (
      repeat' (first | exact trivial | apply And.intro)
      all_goals intro e
      all_goals first | exact absurd e (by decide +kernel) | rw [← e]))

/-- The memory component of a lifted store effect (`storeEffect`, possibly under `atFlags`). -/
syntax "store_mem" : tactic
macro_rules
  | `(tactic| store_mem) => `(tactic| first
      | exact storeEffect_mem
      | (simp only [X86Proofs.Lift.atFlags]; exact storeEffect_mem))

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
