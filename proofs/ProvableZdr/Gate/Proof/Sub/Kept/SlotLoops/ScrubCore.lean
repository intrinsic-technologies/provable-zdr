import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDefs

/-! # Shared row facts and register bounds for the scrub loops -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup
open X86.Syntax (Reg)

/-! ## Small facts -/

theorem on_at {h : List Edge} {s : KernelState} {pc : Nat} (ip : s.RIP.toNat = pc) :
    onSpan h (Machine.ThreadContext.capture s) (Span.at pc) :=
  ⟨by show pc ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ pc; omega, List.nil_prefix⟩

theorem on_in {h : List Edge} {s : KernelState} {lo hi : Nat} (l : lo ≤ s.RIP.toNat)
    (r : s.RIP.toNat ≤ hi) : onSpan h (Machine.ThreadContext.capture s) ⟨lo, hi, []⟩ :=
  ⟨l, r, List.nil_prefix⟩

/-- No span of `L` holds `pc`. -/
theorem off_spans {L : List Span} {g : List Edge} {ctx : Machine.ThreadContext} {pc : Nat}
    (ip : ctx.RIP.toNat = pc) (off : ∀ p ∈ L, pc < p.lo ∨ p.hi < pc)
    (on : ∃ p ∈ L, onSpan g ctx p) : False := by
  obtain ⟨p, mem, lo, hi, _⟩ := on
  rcases off p mem with o | o <;> omega

/-- A register row without bytes or dead spans holds given its source facts. -/
theorem holds_of_src {r : Row} (closed : r.closed = true) (nb : r.bytes = []) (nd : r.dead = [])
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Row.holds_regs_src r closed
    (fun pc _ => by
      intro h s w i u es _ _ _ _ _ _ _ a q
      obtain ⟨p, hp, _⟩ := q
      rw [nb] at hp
      cases hp)
    nb (fun p m => by rw [nd] at m; cases m) inv src

/-- A `regDisp` store of the write census whose bytes miss `ACTIVE` and the child slot keeps
them. -/
theorem keep_of_regDisp {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (nowrap : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd < 2 ^ 64)
    (miss : ∀ j < wd,
      ¬ Sub.MTruncate.ChildSlotAddress ((WriteCensus.gpr64 s reg).toNat + disp.toNat + j)) :
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro a addr
  apply (spec inv sel ip step).1 a
  rintro ⟨j, hj, rfl⟩
  have one : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at addr
  exact miss j hj addr

theorem ripOf {s : KernelState} {pc : Nat} (ip : s.RIP.toNat = pc) (small : pc < 2 ^ 64) :
    s.RIP = BitVec.ofNat 64 pc :=
  BitVec.eq_of_toNat_eq (by rw [ip]; simp [Nat.mod_eq_of_lt small])

theorem and7 (r : BitVec 64) : (r &&& 7).toNat = r.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod r.toNat 3

theorem beq_false {x y : BitVec 64} (e : (x == y) = false) : x ≠ y := by
  intro h
  rw [h] at e
  simp at e

theorem beq_true {x y : BitVec 64} (e : (x == y) = true) : x = y := by
  simpa using e

/-! ## Arithmetic of the invariants -/

/-- At the byte loop's store. -/
def IA (rP rC : Reg) (v : Reg → BitVec 64) : Prop :=
  (v .r14).toNat ≤ 0x100010 ∧ (v rP).toNat + (v rC).toNat = 0x4510c0 + (v .r14).toNat % 8 ∧
    1 ≤ (v rC).toNat ∧ (v rC).toNat ≤ (v .r14).toNat % 8

/-- Between the two loops. -/
def IB (rP : Reg) (v : Reg → BitVec 64) : Prop :=
  (v .r14).toNat ≤ 0x100010 ∧ (v rP).toNat = 0x4510c0 + (v .r14).toNat % 8

/-- At the unrolled loop's stores. -/
def IC (rP rC : Reg) (v : Reg → BitVec 64) : Prop :=
  0x4510c0 ≤ (v rP).toNat ∧ (v rP).toNat + 8 ≤ (v rC).toNat ∧ ((v rC).toNat - (v rP).toNat) % 8 = 0

theorem ia_entry {r : BitVec 64} (bnd : r.toNat ≤ 0x100010) (z : (r &&& 7 == 0) = false) :
    r.toNat ≤ 0x100010 ∧ (0x4510c0 : BitVec 64).toNat + (r &&& 7).toNat = 0x4510c0 + r.toNat % 8 ∧
      1 ≤ (r &&& 7).toNat ∧ (r &&& 7).toNat ≤ r.toNat % 8 := by
  have a := and7 r
  have nz := beq_false z
  have nz' : (r &&& 7).toNat ≠ 0 := fun e => nz (BitVec.eq_of_toNat_eq (by simpa using e))
  refine ⟨bnd, ?_, by omega, by omega⟩
  rw [a]
  rfl

theorem ia_back {p c r : BitVec 64}
    (ia : r.toNat ≤ 0x100010 ∧ p.toNat + c.toNat = 0x4510c0 + r.toNat % 8 ∧ 1 ≤ c.toNat ∧
      c.toNat ≤ r.toNat % 8)
    (z : (c - 1 == 0) = false) :
    r.toNat ≤ 0x100010 ∧ (p + 1).toNat + (c - 1).toNat = 0x4510c0 + r.toNat % 8 ∧
      1 ≤ (c - 1).toNat ∧ (c - 1).toNat ≤ r.toNat % 8 := by
  have nz := beq_false z
  obtain ⟨b1, b2, b3, b4⟩ := ia
  have nz' : (c - 1).toNat ≠ 0 := fun e => nz (BitVec.eq_of_toNat_eq (by simpa using e))
  refine ⟨b1, ?_, ?_, ?_⟩ <;> bv_omega

theorem ib_entry {r : BitVec 64} (bnd : r.toNat ≤ 0x100010) (z : (r &&& 7 == 0) = true) :
    r.toNat ≤ 0x100010 ∧ (0x4510c0 : BitVec 64).toNat = 0x4510c0 + r.toNat % 8 := by
  have a := and7 r
  have z' := beq_true z
  rw [z'] at a
  refine ⟨bnd, ?_⟩
  simp at a
  show 0x4510c0 = _
  omega

theorem ib_back {p c r : BitVec 64}
    (ia : r.toNat ≤ 0x100010 ∧ p.toNat + c.toNat = 0x4510c0 + r.toNat % 8 ∧ 1 ≤ c.toNat ∧
      c.toNat ≤ r.toNat % 8)
    (z : (c - 1 == 0) = true) :
    r.toNat ≤ 0x100010 ∧ (p + 1).toNat = 0x4510c0 + r.toNat % 8 := by
  have z' := beq_true z
  obtain ⟨b1, b2, b3, b4⟩ := ia
  have c1 : c.toNat = 1 := by bv_omega
  refine ⟨b1, ?_⟩
  bv_omega

theorem ic_lea {p r : BitVec 64} (bnd : r.toNat ≤ 0x100010) (p0 : p.toNat = 0x4510c0 + r.toNat % 8)
    (cf : decide ((r.setWidth 32).toNat < 8) = false) :
    0x4510c0 ≤ p.toNat ∧ p.toNat + 8 ≤ (r + 0x4510c0).toNat ∧
      ((r + 0x4510c0).toNat - p.toNat) % 8 = 0 := by
  have w : (r.setWidth 32).toNat = r.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [w, decide_eq_false_iff_not] at cf
  have e : (r + 0x4510c0).toNat = r.toNat + 0x4510c0 := by bv_omega
  rw [e]
  omega

theorem ic_loop {p c : BitVec 64}
    (ic : 0x4510c0 ≤ p.toNat ∧ p.toNat + 8 ≤ c.toNat ∧ (c.toNat - p.toNat) % 8 = 0)
    (z : (p + 8 - c == 0) = false) :
    0x4510c0 ≤ (p + 8).toNat ∧ (p + 8).toNat + 8 ≤ c.toNat ∧ (c.toNat - (p + 8).toNat) % 8 = 0 := by
  have nz := beq_false z
  obtain ⟨b1, b2, b3⟩ := ic
  have e : (p + 8).toNat = p.toNat + 8 := by bv_omega
  have ne : (p + 8).toNat ≠ c.toNat := by
    intro h
    apply nz
    have : p + 8 = c := BitVec.eq_of_toNat_eq h
    rw [this]
    simp
  rw [e] at ne ⊢
  omega

/-! ## The rows -/

/-- The byte loop's store. -/
def rowA (b : Nat) (rP rC : Reg) : Row where
  anchors := [Span.at (b + 14), Span.at (b + 25)]
  live := [Span.at (b + 16)]
  regs := [rP, rC, .r14]
  byHand := [b + 16]

/-- From the byte loop's exits to the `jb`. -/
def rowB (b : Nat) (rP : Reg) : Row where
  anchors := [Span.at (b + 14), Span.at (b + 25)]
  live := [⟨b + 27, b + 31, []⟩]
  regs := [rP, .r14]

/-- The unrolled loop's stores. -/
def rowC (b : Nat) (rP rC : Reg) : Row where
  anchors := [Span.at (b + 33), Span.at (b + 78)]
  live := [⟨b + 40, b + 67, []⟩]
  regs := [rP, rC]
  byHand := [b + 40, b + 43, b + 47, b + 51, b + 55, b + 59, b + 63, b + 67]

/-- The store PCs of one scrub. -/
def scrubPCs (b : Nat) : List Nat :=
  [b + 16, b + 40, b + 43, b + 47, b + 51, b + 55, b + 59, b + 63, b + 67]

/-! ## The instance facts -/

/-- Kept registers. -/
abbrev Keeps (rs : List Reg) (t u : KernelState) : Prop := ∀ r ∈ rs, u.regValue r = t.regValue r

/-- Static control-flow, register-effect and store certificates of one scrub loop. -/
structure ScrubRows (b : Nat) (rP rC : Reg) : Prop where
  small : b + 80 < 2 ^ 64
  closedA : (rowA b rP rC).closed = true
  closedB : (rowB b rP).closed = true
  closedC : (rowC b rP rC).closed = true
  p3 : PrevOK (b, b + 3) = true
  p10 : PrevOK (b + 3, b + 10) = true
  p14 : PrevOK (b + 10, b + 14) = true
  p19 : PrevOK (b + 16, b + 19) = true
  p22 : PrevOK (b + 19, b + 22) = true
  p25 : PrevOK (b + 22, b + 25) = true
  p31 : PrevOK (b + 27, b + 31) = true
  p33 : PrevOK (b + 31, b + 33) = true
  p71 : PrevOK (b + 67, b + 71) = true
  p75 : PrevOK (b + 71, b + 75) = true
  p78 : PrevOK (b + 75, b + 78) = true
  r16 : ReleasePC.reached (b + 16) = true
  r27 : ReleasePC.reached (b + 27) = true
  r80 : ReleasePC.reached (b + 80) = true
  s0 : OwnStep b fun t u => u.regValue rC = t.regValue .r14 ∧ Keeps [.r14] t u
  s3 : OwnStep (b + 3) fun t u => u.regValue rP = 0x4510c0 ∧ Keeps [rC, .r14] t u
  s10 : OwnStep (b + 10) fun t u => (u.regValue rC = t.regValue rC &&& 7 ∧
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (t.regValue rC &&& 7 == 0)) ∧ Keeps [rP, .r14] t u
  j14 : JccAt (b + 14) (b + 27) (b + 16) 4
  s16 : OwnStep (b + 16) fun t u => True ∧ Keeps [rP, rC, .r14] t u
  s19 : OwnStep (b + 19) fun t u => u.regValue rP = t.regValue rP + 1 ∧ Keeps [rC, .r14] t u
  s22 : OwnStep (b + 22) fun t u => (u.regValue rC = t.regValue rC - 1 ∧
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (t.regValue rC - 1 == 0)) ∧ Keeps [rP, .r14] t u
  j25 : JccAt (b + 25) (b + 16) (b + 27) 5
  s27 : OwnStep (b + 27) fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).CF =
    decide (((t.regValue .r14).setWidth 32).toNat < 8) ∧ Keeps [rP, .r14] t u
  j31 : JccAt (b + 31) (b + 80) (b + 33) 2
  s33 : OwnStep (b + 33) fun t u => u.regValue rC = t.regValue .r14 + 0x4510c0 ∧ Keeps [rP] t u
  s67 : OwnStep (b + 67) fun t u => True ∧ Keeps [rP, rC] t u
  s71 : OwnStep (b + 71) fun t u => u.regValue rP = t.regValue rP + 8 ∧ Keeps [rC] t u
  s75 : OwnStep (b + 75) fun t u =>
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (t.regValue rP - t.regValue rC == 0) ∧ Keeps [rP, rC] t u
  j78 : JccAt (b + 78) (b + 40) (b + 80) 5
  w16 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 16)) (.regDisp rP.fin (BitVec.ofNat 64 0) 1)
  w40 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 40)) (.regDisp rP.fin (BitVec.ofNat 64 0) 1)
  w43 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 43)) (.regDisp rP.fin (BitVec.ofNat 64 1) 1)
  w47 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 47)) (.regDisp rP.fin (BitVec.ofNat 64 2) 1)
  w51 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 51)) (.regDisp rP.fin (BitVec.ofNat 64 3) 1)
  w55 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 55)) (.regDisp rP.fin (BitVec.ofNat 64 4) 1)
  w59 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 59)) (.regDisp rP.fin (BitVec.ofNat 64 5) 1)
  w63 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 63)) (.regDisp rP.fin (BitVec.ofNat 64 6) 1)
  w67 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 67)) (.regDisp rP.fin (BitVec.ofNat 64 7) 1)

/-- Loop rows and a length bound at their entry. -/
structure Scrub (b : Nat) (rP rC : Reg) : Prop where
  small : b + 80 < 2 ^ 64
  closedA : (rowA b rP rC).closed = true
  closedB : (rowB b rP).closed = true
  closedC : (rowC b rP rC).closed = true
  p3 : PrevOK (b, b + 3) = true
  p10 : PrevOK (b + 3, b + 10) = true
  p14 : PrevOK (b + 10, b + 14) = true
  p19 : PrevOK (b + 16, b + 19) = true
  p22 : PrevOK (b + 19, b + 22) = true
  p25 : PrevOK (b + 22, b + 25) = true
  p31 : PrevOK (b + 27, b + 31) = true
  p33 : PrevOK (b + 31, b + 33) = true
  p71 : PrevOK (b + 67, b + 71) = true
  p75 : PrevOK (b + 71, b + 75) = true
  p78 : PrevOK (b + 75, b + 78) = true
  r16 : ReleasePC.reached (b + 16) = true
  r27 : ReleasePC.reached (b + 27) = true
  r80 : ReleasePC.reached (b + 80) = true
  bound : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = b →
    (s.regValue .r14).toNat ≤ 0x100010
  s0 : OwnStep b fun t u => u.regValue rC = t.regValue .r14 ∧ Keeps [.r14] t u
  s3 : OwnStep (b + 3) fun t u => u.regValue rP = 0x4510c0 ∧ Keeps [rC, .r14] t u
  s10 : OwnStep (b + 10) fun t u => (u.regValue rC = t.regValue rC &&& 7 ∧
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (t.regValue rC &&& 7 == 0)) ∧ Keeps [rP, .r14] t u
  j14 : JccAt (b + 14) (b + 27) (b + 16) 4
  s16 : OwnStep (b + 16) fun t u => True ∧ Keeps [rP, rC, .r14] t u
  s19 : OwnStep (b + 19) fun t u => u.regValue rP = t.regValue rP + 1 ∧ Keeps [rC, .r14] t u
  s22 : OwnStep (b + 22) fun t u => (u.regValue rC = t.regValue rC - 1 ∧
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (t.regValue rC - 1 == 0)) ∧ Keeps [rP, .r14] t u
  j25 : JccAt (b + 25) (b + 16) (b + 27) 5
  s27 : OwnStep (b + 27) fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).CF =
    decide (((t.regValue .r14).setWidth 32).toNat < 8) ∧ Keeps [rP, .r14] t u
  j31 : JccAt (b + 31) (b + 80) (b + 33) 2
  s33 : OwnStep (b + 33) fun t u => u.regValue rC = t.regValue .r14 + 0x4510c0 ∧ Keeps [rP] t u
  s67 : OwnStep (b + 67) fun t u => True ∧ Keeps [rP, rC] t u
  s71 : OwnStep (b + 71) fun t u => u.regValue rP = t.regValue rP + 8 ∧ Keeps [rC] t u
  s75 : OwnStep (b + 75) fun t u =>
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (t.regValue rP - t.regValue rC == 0) ∧ Keeps [rP, rC] t u
  j78 : JccAt (b + 78) (b + 40) (b + 80) 5
  w16 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 16)) (.regDisp rP.fin (BitVec.ofNat 64 0) 1)
  w40 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 40)) (.regDisp rP.fin (BitVec.ofNat 64 0) 1)
  w43 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 43)) (.regDisp rP.fin (BitVec.ofNat 64 1) 1)
  w47 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 47)) (.regDisp rP.fin (BitVec.ofNat 64 2) 1)
  w51 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 51)) (.regDisp rP.fin (BitVec.ofNat 64 3) 1)
  w55 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 55)) (.regDisp rP.fin (BitVec.ofNat 64 4) 1)
  w59 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 59)) (.regDisp rP.fin (BitVec.ofNat 64 5) 1)
  w63 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 63)) (.regDisp rP.fin (BitVec.ofNat 64 6) 1)
  w67 : WriteCensus.WriteSpec (BitVec.ofNat 64 (b + 67)) (.regDisp rP.fin (BitVec.ofNat 64 7) 1)

theorem Scrub.toScrubRows {b rP rC} (F : Scrub b rP rC) : ScrubRows b rP rC :=
  { F with }

/-- Loop rows whose entry bound uses the source facts at that entry. -/
structure ScrubS (b : Nat) (rP rC : Reg) : Prop extends ScrubRows b rP rC where
  bound : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = b →
    (s.regValue .r14).toNat ≤ 0x100010

theorem Scrub.toSrc {b rP rC} (F : Scrub b rP rC) : ScrubS b rP rC :=
  ⟨F.toScrubRows, fun inv _ => F.bound inv⟩

theorem onA (b : Nat) (rP rC : Reg) {h : List Edge} {s : KernelState} (ip : s.RIP.toNat = b + 16) :
    ∃ p ∈ (rowA b rP rC).live, onSpan h (Machine.ThreadContext.capture s) p :=
  ⟨_, by simp [rowA], on_at ip⟩

theorem onC (b : Nat) (rP rC : Reg) {h : List Edge} {s : KernelState} (lo : b + 40 ≤ s.RIP.toNat)
    (hi : s.RIP.toNat ≤ b + 67) :
    ∃ p ∈ (rowC b rP rC).live, onSpan h (Machine.ThreadContext.capture s) p :=
  ⟨_, by simp [rowC], on_in lo hi⟩

theorem gpr_eq (s : KernelState) (r : Reg) : WriteCensus.gpr64 s r.fin = s.regValue r := rfl

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
