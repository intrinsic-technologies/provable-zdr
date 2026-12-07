import ProvableZdr.Gate.Proof.Sub.Pid1Stack.KeepTable
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Rsp

/-! # PID 1's gate instructions keep the protected bytes

`gate_keeps`: a selected PID-1 gate instruction leaves every `Guarded` byte unchanged. Those are
the live return slots and, while `gate_phase`'s frame is live and the RIP is outside its prologue,
its save area `[0x447fd0, 0x447ff8)` (saved `%r12` to `%r15` and `%rbp`). The proof reads the row's window off the WRITE
census (`WriteCensus.All.writeSpec_of_reached`) and the checked table (`allEntries_keepOk`), and
places the protected bytes with the source `Pid1Frames` (`KeepCtx`):
* the top-slot chain puts every live slot at or above `RSP + d` (`KeepCtx.above`);
* the archived `Pid1Frames` at each CALL puts each slot `+ 8` in a candidate `RSP` interval of
  its CALL row (`KeepCtx.frames`);
* the `RSP` intervals, panic intervals included, bound the windows at `RSP`.

Table store objects come from the source `HoldsAt gateTable` (`Census.Prov.casesAt`). Pointer
stores use `pointerStore_frame_of_table`, carried here as the explicit hypothesis
`PointerStoreFrame` (the same statement without the caller guard). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

namespace Sub.Pid1Stack

/-- Local statement of `Census.Prov.pointerStore_frame_of_table`
(`Census/Prov/PointerFrame.lean`) without its caller-guard conjunct, over its table. -/
def PointerStoreFrame : Prop :=
  ∀ {h s w i u es site}, Invariant installed h s w → Control.selected s →
    s.RIP.toNat ∈ Census.Prov.pointerStorePCs → Census.Prov.pointerStoreAt s.RIP.toNat = some site →
    Prov.HoldsAt Prov.gateTable h s (Machine.ThreadContext.capture s) →
    Engine.step P s (.run i) = .next u es →
    ∃ alt ∈ site.alternatives, ∃ a, alt.object.start.At h a ∧
      ∀ b, (b < a ∨ a + alt.object.capacity ≤ b) → Control.gateByte u b = Control.gateByte s b

/-- The swap needs no new leaf: the full statement of `pointerStore_frame_of_table`, with its
caller-guard conjunct `guard` (there `∀ call ∈ alt.caller.toList, (returnGuard 0 call).Holds h s
(capture s)`), gives `PointerStoreFrame` by dropping that conjunct. Same premises, weaker
conclusion. -/
theorem pointerStoreFrame_of_guarded
    {guard : Census.Prov.PointerAlternative → List Edge → KernelState → Prop}
    (real : ∀ {h s w i u es site}, Invariant installed h s w → Control.selected s →
      s.RIP.toNat ∈ Census.Prov.pointerStorePCs → Census.Prov.pointerStoreAt s.RIP.toNat = some site →
      Prov.HoldsAt Prov.gateTable h s (Machine.ThreadContext.capture s) →
      Engine.step P s (.run i) = .next u es →
      ∃ alt ∈ site.alternatives, ∃ a, alt.object.start.At h a ∧ guard alt h s ∧
        ∀ b, (b < a ∨ a + alt.object.capacity ≤ b) → Control.gateByte u b = Control.gateByte s b) :
    PointerStoreFrame :=
  fun inv on listed found facts step =>
    let ⟨alt, mem, a, start, _, frame⟩ := real inv on listed found facts step
    ⟨alt, mem, a, start, frame⟩

/-- The protected bytes of stack `cs` at RIP `pc`. -/
def Guarded (cs : List CallFrame) (pc b : Nat) : Prop :=
  (∃ f ∈ cs, f.slot.toNat ≤ b ∧ b < f.slot.toNat + 8) ∨
    ((∃ f ∈ cs, f.slot.toNat = 0x447ff8) ∧ isPhasePro pc = false ∧ 0x447fd0 ≤ b ∧ b < 0x447ff8)

/-- The facts at PID 1's visible context: RIP `pc`, `RSP = r`, call stack `cs`. -/
structure KeepCtx (cs : List CallFrame) (pc r : Nat) : Prop where
  top : TopAt (topSpec pc) cs r
  link : Linked cs
  rsp : (rspIn pc).1 ≤ r ∧ r ≤ (rspIn pc).2
  cand : ∃ v ∈ rspCands pc, v.1 ≤ r ∧ r ≤ v.2
  frames : ∀ f ∈ cs, f.edge.before.RIP.toNat ∈ callRowPCs ∧
    (rspIn f.edge.before.RIP.toNat).1 ≤ f.slot.toNat + 8 ∧
    f.slot.toNat + 8 ≤ (rspIn f.edge.before.RIP.toNat).2 ∧
    (∃ v ∈ rspCands f.edge.before.RIP.toNat, v.1 ≤ f.slot.toNat + 8 ∧ f.slot.toNat + 8 ≤ v.2) ∧
    f.slot.toNat + 8 = (stackPtr f.edge.before).toNat

/-! ## Placing the protected bytes -/

theorem KeepCtx.above {cs pc r} (k : KeepCtx cs pc r) {ds : List Nat} (t : topSpec pc = .offs ds) :
    ∀ g ∈ cs, ∃ d ∈ ds, r + d ≤ g.slot.toNat := by
  intro g mem
  have top := k.top
  rw [t] at top
  obtain ⟨f, tail, rfl, d, dm, slot⟩ := top
  exact ⟨d, dm, by have := (linked_bounds k.link g mem).1; omega⟩

theorem KeepCtx.empty {cs pc r} (k : KeepCtx cs pc r) (t : topSpec pc = .empty) : cs = [] := by
  have top := k.top
  rw [t] at top
  exact top

theorem belowTop_sound {cs pc r hi} (k : KeepCtx cs pc r) (ok : belowTop pc hi = true) :
    ∀ g ∈ cs, hi ≤ g.slot.toNat := by
  intro g mem
  unfold belowTop at ok
  cases t : topSpec pc with
  | free => rw [t] at ok; cases ok
  | empty => rw [k.empty t] at mem; cases mem
  | offs ds =>
    rw [t] at ok
    dsimp only at ok
    obtain ⟨d, dm, le⟩ := k.above t g mem
    have := of_decide_eq_true (List.all_eq_true.mp ok d dm)
    have := k.rsp
    omega

theorem noPhase_sound {cs pc r} (k : KeepCtx cs pc r) (ok : noPhase pc = true) :
    ∀ g ∈ cs, 0x447ff8 < g.slot.toNat := by
  intro g mem
  unfold noPhase at ok
  cases t : topSpec pc with
  | free => rw [t] at ok; cases ok
  | empty => rw [k.empty t] at mem; cases mem
  | offs ds =>
    rw [t] at ok
    dsimp only at ok
    obtain ⟨d, dm, le⟩ := k.above t g mem
    have := of_decide_eq_true (List.all_eq_true.mp ok d dm)
    have := k.rsp
    omega

theorem slotFree_sound {cs pc r lo hi} (k : KeepCtx cs pc r) (ok : slotFree lo hi = true) :
    ∀ g ∈ cs, g.slot.toNat + 8 ≤ lo ∨ hi ≤ g.slot.toNat := by
  intro g mem
  obtain ⟨call, _, _, ⟨v, vm, vb⟩, _⟩ := k.frames g mem
  have c := List.all_eq_true.mp (List.all_eq_true.mp ok _ call) v vm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c
  omega

theorem guarded_out {cs pc lo hi}
    («slots» : ∀ g ∈ cs, g.slot.toNat + 8 ≤ lo ∨ hi ≤ g.slot.toNat)
    (r12 : (∃ f ∈ cs, f.slot.toNat = 0x447ff8) → isPhasePro pc = false →
      hi ≤ 0x447fd0 ∨ 0x447ff8 ≤ lo) :
    ∀ b, Guarded cs pc b → b < lo ∨ hi ≤ b := by
  intro b g
  rcases g with ⟨f, mem, l, u⟩ | ⟨ph, pro, l, u⟩
  · rcases «slots» f mem with c | c <;> omega
  · rcases r12 ph pro with c | c <;> omega

theorem r12_out {cs pc r lo hi} (k : KeepCtx cs pc r) (ok : r12Free lo hi = true ∨ noPhase pc = true)
    (ph : ∃ f ∈ cs, f.slot.toNat = 0x447ff8) : hi ≤ 0x447fd0 ∨ 0x447ff8 ≤ lo := by
  obtain ⟨f, mem, eq⟩ := ph
  rcases ok with c | c
  · simpa only [r12Free, Bool.or_eq_true, decide_eq_true_eq] using c
  · have := noPhase_sound k c f mem
    omega

theorem absOk_sound {cs pc r lo hi} (k : KeepCtx cs pc r) (ok : absOk pc lo hi = true) :
    ∀ b, Guarded cs pc b → b < lo ∨ hi ≤ b := by
  simp only [absOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_, sl⟩, rr⟩ := ok
  refine guarded_out (fun g mem => ?_) (fun ph _ => r12_out k rr ph)
  rcases sl with sf | bt
  · exact slotFree_sound k sf g mem
  · exact .inr (belowTop_sound k bt g mem)

/-- A table object written at `pc` misses the protected bytes. -/
theorem objOk_sound {h : List Edge} {pc r a : Nat} {o : Prov.ObjectBound}
    (k : KeepCtx (callStack h) pc r) (ok : objOk pc o = true) (at_ : o.start.At h a) :
    ∀ b, Guarded (callStack h) pc b → b < a ∨ a + o.capacity ≤ b := by
  obtain ⟨base, den, eq⟩ := at_
  unfold objOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨off0, rest⟩ := ok
  have aEq : a = base + o.start.offset.toNat := by omega
  split at rest
  · rename_i addr hb
    rw [hb] at den
    have bEq : base = addr := den
    subst bEq
    intro b g
    have := absOk_sound k rest b g
    omega
  · rename_i hb
    rw [hb] at den
    have bEq : base = Control.phaseSP := den
    subst bEq
    intro b g
    have := absOk_sound k rest b g
    omega
  · rename_i c hb
    rw [hb] at den
    obtain ⟨f, top, cpc, bv⟩ := den
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at rest
    obtain ⟨⟨cOk, _⟩, rr⟩ := rest
    obtain ⟨t, hcs⟩ : ∃ t, callStack h = f :: t := by
      cases hc : callStack h with
      | nil => rw [hc] at top; cases top
      | cons f' t =>
        rw [hc] at top
        simp only [List.getElem?_cons_zero, Option.some.injEq] at top
        exact ⟨t, by rw [top]⟩
    have kf := k.frames f (by rw [hcs]; exact List.mem_cons_self)
    obtain ⟨_, ilo, ihi, _, slotEq⟩ := kf
    have cpc' : callPC f = c := cpc
    rw [cpc] at ilo ihi
    have baseEq : base = f.slot.toNat + 8 := by rw [bv, slotEq]; rfl
    have link := k.link
    rw [hcs] at link
    have «slots» : ∀ g ∈ callStack h, g.slot.toNat + 8 ≤ a ∨ a + o.capacity ≤ g.slot.toNat := by
      rw [hcs]
      intro g mem
      rcases List.mem_cons.mp mem with rfl | inT
      · exact .inl (by omega)
      · cases t with
        | nil => cases inT
        | cons g' t' =>
          obtain ⟨⟨ds, spec, d, dm, gslot⟩, rest'⟩ := link
          unfold callerOk at cOk
          rw [← cpc', spec] at cOk
          dsimp only at cOk
          have dk := of_decide_eq_true (List.all_eq_true.mp cOk d dm)
          have := (linked_bounds rest' g inT).1
          exact .inr (by omega)
    refine guarded_out «slots» (fun ph _ => ?_)
    have := r12_out k rr ph
    omega
  · cases rest

/-- A non-pointer row's census window misses the protected bytes. -/
theorem kindOk_sound {cs pc} {s : KernelState} {wk : WriteCensus.WriteKind}
    (k : KeepCtx cs pc (stackPtr s).toNat) (ok : kindOk pc wk = true) :
    ∀ b, Guarded cs pc b → ¬ wk.MayWrite s b := by
  intro b g mw
  cases wk with
  | none => exact mw
  | const base w =>
    obtain ⟨j, hj, rfl⟩ := mw
    simp only [kindOk] at ok
    have lt : base.toNat + w < 2 ^ 64 := by
      have ok' := ok
      simp only [absOk, Bool.and_eq_true, decide_eq_true_eq] at ok'
      exact ok'.1.1
    have eq : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have := absOk_sound k ok _ g
    rw [eq] at this
    omega
  | push =>
    obtain ⟨j, hj, rfl⟩ := mw
    simp only [kindOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      Bool.or_eq_true] at ok
    exact push_out k ok j hj g
  | call len =>
    obtain ⟨j, hj, rfl⟩ := mw
    simp only [kindOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      Bool.or_eq_true] at ok
    exact push_out k ok j hj g
  | regDisp reg disp w =>
    obtain ⟨j, hj, rfl⟩ := mw
    simp only [kindOk, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨r4, rel⟩ := ok
    obtain rfl : reg = 4 := Fin.ext r4
    simp only [relOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at rel
    obtain ⟨⟨⟨dlt, wlt⟩, top⟩, rr⟩ := rel
    have rs := k.rsp
    have eq : (WriteCensus.gpr64 s 4 + disp + BitVec.ofNat 64 j).toNat =
        (stackPtr s).toNat + disp.toNat + j := by
      change (stackPtr s + disp + BitVec.ofNat 64 j).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
        Nat.mod_eq_of_lt (a := (stackPtr s).toNat + disp.toNat) (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [eq] at g
    rcases g with ⟨f, mem, l, u⟩ | ⟨ph, pro, l, u⟩
    · cases t : topSpec pc with
      | free => rw [t] at top; cases top
      | empty => rw [k.empty t] at mem; cases mem
      | offs ds =>
        rw [t] at top
        dsimp only at top
        obtain ⟨d, dm, le⟩ := k.above t f mem
        have := of_decide_eq_true (List.all_eq_true.mp top d dm)
        omega
    · rcases rr with (c | c) | c
      · simp only [r12Free, Bool.or_eq_true, decide_eq_true_eq] at c
        omega
      · obtain ⟨f, mem, e⟩ := ph
        have := noPhase_sound k c f mem
        omega
      · rw [c] at pro
        cases pro
  | regIdx _ _ _ _ _ => simp [kindOk] at ok
  | rep _ => simp [kindOk] at ok
where
  push_out {cs pc} {s : KernelState} (k : KeepCtx cs pc (stackPtr s).toNat)
      (ok : (8 ≤ (rspIn pc).1 ∧ ¬topSpec pc = .free) ∧
        ((((rspCands pc).all fun v => r12Free (v.1 - 8) v.2) = true ∨ noPhase pc = true) ∨
          isPhasePro pc = true))
      (j : Nat) (hj : j < 8) (g : Guarded cs pc (pushAddr s + BitVec.ofNat 64 j).toNat) : False := by
    obtain ⟨⟨r8, notFree⟩, rr⟩ := ok
    have rs := k.rsp
    have eq : (pushAddr s + BitVec.ofNat 64 j).toNat = (stackPtr s).toNat - 8 + j := by
      change (stackPtr s - 8 + BitVec.ofNat 64 j).toNat = _
      rw [BitVec.toNat_add, sub8_toNat (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := j) (by omega)]
      exact Nat.mod_eq_of_lt (by have := (stackPtr s).isLt; omega)
    rw [eq] at g
    rcases g with ⟨f, mem, l, u⟩ | ⟨ph, pro, l, u⟩
    · cases t : topSpec pc with
      | free => exact notFree t
      | empty => rw [k.empty t] at mem; cases mem
      | offs ds =>
        obtain ⟨d, _, le⟩ := k.above t f mem
        omega
    · rcases rr with (c | c) | c
      · obtain ⟨v, vm, vb⟩ := k.cand
        have c' := List.all_eq_true.mp c v vm
        simp only [r12Free, Bool.or_eq_true, decide_eq_true_eq] at c'
        omega
      · obtain ⟨f, mem, e⟩ := ph
        have := noPhase_sound k c f mem
        omega
      · rw [c] at pro
        cases pro

/-! ## The facts at the visible context -/

theorem keepCtx_of {h s w} (inv : Invariant installed h s w) (frames : Pid1Frames h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1Frames pre x.before)
    (active : Control.selected s) : KeepCtx (callStack h) s.RIP.toNat (stackPtr s).toNat := by
  have shownS := Control.activeContext active.1 active.2
  obtain ⟨okS, _⟩ := frames.2.1.visible _ shownS
  have okP : PanicAt s.RIP.toNat (stackPtr s).toNat := frames.2.2.2.1.visible _ shownS
  refine ⟨frames.2.2.1.visible _ shownS, frames.2.2.1.linked, rspIn_ctx okS,
    cands_of (stackPtr s).isLt okP okS, fun f member => ?_⟩
  obtain ⟨row, lo, hi⟩ := frame_source inv (fun split => (arch split).2.1) member
  simp only [callRowOk, Bool.and_eq_true, decide_eq_true_eq] at row
  obtain ⟨⟨⟨⟨⟨_, big⟩, _⟩, _⟩, _⟩, _⟩ := row
  have slotEq : f.slot.toNat + 8 = (stackPtr f.edge.before).toNat := by
    change (stackPtr f.edge.before - 8).toNat + 8 = _
    rw [sub8_toNat (by omega)]
    omega
  obtain ⟨origin, i, dec, sel, ord, len⟩ := callStack_origin member
  obtain ⟨pre, tail, split⟩ := List.append_of_mem origin
  have shown := Control.activeContext sel.1 sel.2
  have okR : RspOk (Machine.ThreadContext.capture f.edge.before) :=
    ((arch split).2.1.visible _ shown).1
  have okP' : PanicAt f.edge.before.RIP.toNat (stackPtr f.edge.before).toNat :=
    (arch split).2.2.2.1.visible _ shown
  obtain ⟨v, vm, vb⟩ := cands_of (stackPtr f.edge.before).isLt okP' okR
  obtain ⟨np, rowMem⟩ := frame_row inv member
  have inRows : f.edge.before.RIP.toNat ∈ callRowPCs := List.mem_filterMap.mpr ⟨_, rowMem, rfl⟩
  exact ⟨inRows, by omega, by omega, ⟨v, vm, by omega, by omega⟩, slotEq⟩

/-! ## The step -/

/-- A selected PID-1 gate instruction keeps every protected byte. -/
theorem gate_keeps (ptr : PointerStoreFrame) {h s w i u es} (inv : Invariant installed h s w)
    (frames : Pid1Frames h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1Frames pre x.before)
    (facts : Prov.HoldsAt Prov.gateTable h s (Machine.ThreadContext.capture s))
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ b, Guarded (callStack h) s.RIP.toNat b → Control.gateByte u b = Control.gateByte s b := by
  have k := keepCtx_of inv frames arch active
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨wk, mem, spec⟩ := WriteCensus.All.writeSpec_of_reached reached
  have frame := (spec inv active rfl step).1
  have ok := List.all_eq_true.mp allEntries_keepOk _ mem
  simp only [keepRowOk] at ok
  intro b g
  cases hp : Census.Prov.pointerStoreAt s.RIP.toNat with
  | some site =>
    rw [hp] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨listed, alts⟩ := ok
    obtain ⟨alt, am, a, at_, keep⟩ := ptr inv active listed hp facts step
    exact keep b (objOk_sound k (List.all_eq_true.mp alts alt am) at_ b g)
  | none =>
    rw [hp] at ok
    simp only [Bool.or_eq_true] at ok
    apply frame
    rcases ok with kk | tt
    · exact kindOk_sound k kk b g
    · intro mw
      obtain ⟨c, cm, holds⟩ := Prov.cases_of_table facts
      obtain ⟨p, pm, peq⟩ := List.any_eq_true.mp (List.all_eq_true.mp tt c cm)
      simp only [Bool.and_eq_true, beq_iff_eq] at peq
      obtain ⟨a, at_, _, inside⟩ := holds.2.1 p pm
      rw [peq.1] at inside
      have := inside b mw
      have := objOk_sound k peq.2 at_ b g
      omega

/-- The two byte facts of `GateRunKeeps`: every live return slot, and the 40 bytes of
`gate_phase`'s save area while its frame is live outside its prologue. -/
theorem gate_keeps_bytes (ptr : PointerStoreFrame) {h s w i u es} (inv : Invariant installed h s w)
    (frames : Pid1Frames h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1Frames pre x.before)
    (facts : Prov.HoldsAt Prov.gateTable h s (Machine.ThreadContext.capture s))
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    (∀ f ∈ callStack h, ∀ j < 8,
      Control.gateByte u (f.slot + BitVec.ofNat 64 j).toNat =
        Control.gateByte s (f.slot + BitVec.ofNat 64 j).toNat) ∧
    ((∃ f ∈ callStack h, f.continuation = 0x400025 ∧ f.slot = 0x447ff8) →
      s.RIP ∉ phaseProPCs → ∀ j < 40,
        Control.gateByte u (0x447fd0 + j) = Control.gateByte s (0x447fd0 + j)) := by
  have keep := gate_keeps ptr inv frames arch facts active gate step
  refine ⟨fun f member j hj => keep _ (.inl ⟨f, member, ?_⟩), fun ⟨f, member, _, slot⟩ notPro j hj =>
    keep _ (.inr ⟨⟨f, member, by rw [slot]; rfl⟩, ?_, by omega, by omega⟩)⟩
  · have bd := frame_slot_bounds inv (fun split => (arch split).2.1) member
    have eq : (f.slot + BitVec.ofNat 64 j).toNat = f.slot.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [eq]
    omega
  · cases hp : isPhasePro s.RIP.toNat with
    | false => rfl
    | true =>
      exfalso
      apply notPro
      obtain ⟨p, pm, pe⟩ := List.any_eq_true.mp hp
      have same : p = s.RIP := BitVec.eq_of_toNat_eq (beq_iff_eq.mp pe)
      exact same ▸ pm

/-! ## The new slot of a CALL -/

/-- A selected PID-1 CALL saves its continuation in its new slot. -/
theorem gate_pushed {h s w i u es} (inv : Invariant installed h s w) (frames : Pid1Frames h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (f : CallFrame) (change : stackChange ⟨s, .run i, u, es⟩ = .push f) : SlotSaved u f := by
  have ord : Ordinary pid1 s i u := by
    by_cases yes : Ordinary pid1 s i u
    · exact yes
    · simp [stackChange, yes] at change
  cases len : gateCallLength s.RIP.toNat with
  | none =>
    simp only [stackChange, active, ord, and_self, ite_true, len] at change
    split at change
    · cases change
    · split at change <;> cases change
  | some n =>
    rw [stackChange_call active ord len] at change
    cases change
    obtain ⟨kind, mem, spec⟩ := All.stepSpec_of_reached (reached_of_call len)
    have ok := List.all_eq_true.mp allEntries_rspOk _ mem
    have pushed := stackChange_call (es := es) active ord len
    have row : callRowOk s.RIP.toNat n = true := by
      cases kind with
      | sys =>
        simp only [entryRspOk, Bool.and_eq_true] at ok
        have keeps := ok.2
        simp only [gateKeepsFrames, Bool.and_eq_true, Option.isNone_iff_eq_none] at keeps
        rw [keeps.1.2] at len
        cases len
      | ord se np =>
        have holds := (spec inv active rfl step).2.1
        simp only [entryRspOk, Bool.and_eq_true] at ok
        have seGood := ok.1
        cases se with
        | callPush m =>
          rw [holds.2] at pushed
          cases pushed
          simp only [seOk, Bool.and_eq_true] at seGood
          exact seGood.1
        | keep | add _ | setConst _ | fromR12 | retireConst _ | retPop =>
          rw [holds.2] at pushed
          cases pushed
    simp only [callRowOk, Bool.and_eq_true, decide_eq_true_eq] at row
    obtain ⟨⟨⟨⟨⟨_, lo⟩, hi⟩, _⟩, _⟩, _⟩ := row
    have inS : (rspIn s.RIP.toNat).1 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ (rspIn s.RIP.toNat).2 :=
      rspIn_ctx (frames.2.1.visible _ (Control.activeContext active.1 active.2)).1
    have slotN : (pushAddr s).toNat = (stackPtr s).toNat - 8 := sub8_toNat (by omega)
    obtain ⟨site, _, ip, length⟩ := gateCallSite_of_length len
    obtain ⟨_, saved, _⟩ := site.live inv.endpoint.refined.machine active ip ord
      (by omega) (by omega)
    rw [length] at saved
    exact saved

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
