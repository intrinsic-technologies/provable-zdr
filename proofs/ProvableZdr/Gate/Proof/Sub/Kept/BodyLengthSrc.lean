import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # The request-body length from archived source facts

The two register rows track the comparisons in `gate_main`. At a `pop r14` anchor,
`phaseR14Slot` identifies the earlier push and the eight bytes that still hold its value.
The source facts at that push are in the current history archive. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.Kept

/-- The saved R14 row at a source state, including a source archived in a later history. -/
def PhaseR14SlotSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → phaseR14Slot.Holds h s

/-! ## The pop anchor: back to the push -/

/-- At `pop r14` (`0x4057f0`, in `gate_phase` under `0x400020`) PID 1 reloads the `%r14` its last
`push r14` (`0x4011a3`) saved, and that push lies strictly earlier. -/
theorem pop_source_src (saved : PhaseR14SlotSrc) {h0 : List Edge}
    {e0 : Edge} {w0 : Cursor} {i : StepInputs} (inv0 : Invariant installed h0 e0.before w0)
    (sf0 : SourceFacts h0 e0.before) (sel0 : Control.selected e0.before) (ip0 : e0.before.RIP = 0x4057f0)
    (chain0 : [0x400020] <+: callSites h0)
    (st : Engine.step P e0.before (.run i) = .next e0.after e0.events) :
    ∃ h1 e1 w1 rest1, h0 = h1 ++ e1 :: rest1 ∧ Invariant installed h1 e1.before w1 ∧
      Control.selected e1.before ∧ e1.before.RIP = 0x4011a3 ∧ [0x400020] <+: callSites h1 ∧
      e0.after.regValue .r14 = e1.before.regValue .r14 := by
  have parts0 := parts_of_src sf0
  have hrsp0 : stackPtr e0.before = 0x447fe0 :=
    BitVec.eq_of_toNat_eq (rsp_exact parts0 sel0 (by rw [ip0]; rfl) rsp_4057f0)
  have slot := saved inv0 sf0
  have onLive : ∃ p ∈ phaseR14Slot.live, onSpan h0 (ThreadContext.capture e0.before) p := by
    exact ⟨⟨0x405734, 0x4057f0, [0x400020]⟩, by simp [phaseR14Slot],
      by show 0x405734 ≤ e0.before.RIP.toNat; rw [ip0]; decide,
      by show e0.before.RIP.toNat ≤ 0x4057f0; rw [ip0]; decide, chain0⟩
  obtain ⟨h1, e1, w1, rest1, i1, hEq1, inv1, dec1, sel1, anch1, _, bytes1, _, _⟩ :=
    slot _ (here_capture sel0) onLive
  rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · simp only [phaseR14Slot, List.mem_cons, List.mem_nil_iff, or_false] at pm
    subst pm
    obtain ⟨ipN, chain1⟩ := rip_of_on pon
    have ip1 : e1.before.RIP = 0x4011a3 := BitVec.eq_of_toNat_eq ipN
    have parts1 := parts_of_src (src_prefix sf0 hEq1)
    have hrsp1 : stackPtr e1.before = 0x447fe8 :=
      BitVec.eq_of_toNat_eq (rsp_exact parts1 sel1 ipN rsp_4011a3)
    have st1 := (after_edge (hEq1 ▸ inv0.reached)).1
    rw [dec1] at st1
    have pushed := (R14.push_4011a3 inv1.endpoint.refined.machine sel1 ip1 hrsp1 st1).2.2
    have saved : R14.R14SlotSaved e0.before (e1.before.regValue .r14) := by
      intro j hj
      rw [bytes1 _ ⟨(0x447fe0, 0x447fe8), by simp [phaseR14Slot], by dsimp only; omega,
        by dsimp only; omega⟩]
      exact pushed j hj
    exact ⟨h1, e1, w1, rest1, hEq1, inv1, sel1, ip1, chain1,
      R14.pop_4057f0 inv0.endpoint.refined.machine sel0 ip0 hrsp0 saved st⟩
  · simp [phaseR14Slot] at pm

/-! ## `r14 < 2^32` on `r14Wide` -/

theorem wide_lt_src (saved : PhaseR14SlotSrc) :
    ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s → ∀ ctx, Here s ctx →
      (∃ p ∈ r14Wide.live, onSpan h ctx p) → (ctx.get .r14).toNat < 2 ^ 32 := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sf ctx here on
    have holds := Row.holds_regs_src r14Wide r14Wide_closed (by simp [r14Wide]) rfl
      (by simp [r14Wide]) inv sf
    obtain ⟨h0, e0, _, rest, _, hEq, _⟩ := holds ctx here on
    rw [hEq] at len
    simp at len
  | succ n ih =>
    intro h s w len inv sf ctx here on
    have holds := Row.holds_regs_src r14Wide r14Wide_closed (by simp [r14Wide]) rfl
      (by simp [r14Wide]) inv sf
    obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, _, _⟩ := holds ctx here on
    rw [regs .r14 (by simp [r14Wide])]
    have sf0 := src_prefix sf hEq
    have st := (after_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    have len0 : h0.length + 1 ≤ n + 1 := by rw [hEq] at len; simp at len; omega
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [r14Wide, List.mem_cons, List.mem_nil_iff, or_false] at pm
      rcases pm with rfl | rfl
      · obtain ⟨ipN, _⟩ := rip_of_on pon
        exact (R14.bswap_400bc4 inv0.endpoint.refined.machine sel0 (BitVec.eq_of_toNat_eq ipN)
          st).2.2
      · obtain ⟨ipN, chain0⟩ := rip_of_on pon
        obtain ⟨h1, e1, w1, rest1, hEq1, inv1, sel1, ip1, chain1, r14eq⟩ :=
          pop_source_src saved inv0 sf0 sel0 (BitVec.eq_of_toNat_eq ipN) chain0 st
        rw [r14eq]
        have len1 : h1.length ≤ n := by rw [hEq1] at len0; simp at len0; omega
        exact ih len1 inv1 (src_prefix sf0 hEq1) _ (here_capture sel1)
          ⟨⟨0x4011a0, 0x4011a3, [0x400020]⟩, by simp [r14Wide],
            by show 0x4011a0 ≤ e1.before.RIP.toNat; rw [ip1]; decide,
            by show e1.before.RIP.toNat ≤ 0x4011a3; rw [ip1]; decide, chain1⟩
    · simp [r14Wide] at pm

/-- `r14 < 2^32` wherever `r14Wide` is live. -/
theorem r14_lt_of_wide_src (saved : PhaseR14SlotSrc) {h s w}
    (inv : Invariant installed h s w) (sf : SourceFacts h s) (sel : Control.selected s)
    (on : ∃ p ∈ r14Wide.live, onSpan h (ThreadContext.capture s) p) :
    (s.regValue .r14).toNat < 2 ^ 32 :=
  wide_lt_src saved h.length (Nat.le_refl _) inv sf _ (here_capture sel) on

/-! ## `r14 ≤ 0x100010` on `r14Bound` -/

theorem bound_le_src (saved : PhaseR14SlotSrc) :
    ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s → ∀ ctx, Here s ctx →
      (∃ p ∈ r14Bound.live, onSpan h ctx p) → (ctx.get .r14).toNat ≤ 0x100010 := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sf ctx here on
    have holds := Row.holds_regs_src r14Bound r14Bound_closed (by simp [r14Bound]) rfl
      (by simp [r14Bound]) inv sf
    obtain ⟨h0, e0, _, rest, _, hEq, _⟩ := holds ctx here on
    rw [hEq] at len
    simp at len
  | succ n ih =>
    intro h s w len inv sf ctx here on
    have holds := Row.holds_regs_src r14Bound r14Bound_closed (by simp [r14Bound]) rfl
      (by simp [r14Bound]) inv sf
    obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
      holds ctx here on
    rw [regs .r14 (by simp [r14Bound])]
    have sf0 := src_prefix sf hEq
    have st := (after_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    have len0 : h0.length + 1 ≤ n + 1 := by rw [hEq] at len; simp at len; omega
    have m0 := inv0.endpoint.refined.machine
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [r14Bound, List.mem_cons, List.mem_nil_iff, or_false] at pm
      rcases pm with rfl | rfl | rfl
      · -- `jb 0x400cca` at `0x400c10`
        obtain ⟨ipN, _⟩ := rip_of_on pon
        have ip0 : e0.before.RIP = 0x400c10 := BitVec.eq_of_toNat_eq ipN
        have wide := r14_lt_of_wide_src saved inv0 sf0 sel0
          ⟨⟨0x400bf1, 0x400c10, []⟩, by simp [r14Wide],
            by show 0x400bf1 ≤ e0.before.RIP.toNat; rw [ip0]; decide,
            by show e0.before.RIP.toNat ≤ 0x400c10; rw [ip0]; decide, List.nil_prefix⟩
        have flags := R14.flags_at_400c10 sf0.prefixMachine sf0.extra.transfers inv0 sel0 ip0
        obtain ⟨selU, keep, dir, cf⟩ := R14.jb_400c10 m0 sel0 ip0 st
        have taken : e0.after.RIP = 0x400cca := by
          rcases dir with d | d
          · exact d
          · exfalso
            obtain ⟨g, onU⟩ := after_anchor_on inv here on hEq stay selU
              (by rw [d]; exact reached_400c16)
            exact not_on_of_all bound_off_400c16 (by show e0.after.RIP.toNat = _; rw [d]; rfl) onU
        have c := cf taken
        rw [flags, R14.cmp32_cf, decide_eq_true_eq, setWidth_toNat_of_lt wide] at c
        rw [keep .r14]
        change _ < 0x3001 at c
        omega
      · -- `jae 0x401174` at `0x400cc4`
        obtain ⟨ipN, _⟩ := rip_of_on pon
        have ip0 : e0.before.RIP = 0x400cc4 := BitVec.eq_of_toNat_eq ipN
        have wide := r14_lt_of_wide_src saved inv0 sf0 sel0
          ⟨⟨0x400ca5, 0x400d93, []⟩, by simp [r14Wide],
            by show 0x400ca5 ≤ e0.before.RIP.toNat; rw [ip0]; decide,
            by show e0.before.RIP.toNat ≤ 0x400d93; rw [ip0]; decide, List.nil_prefix⟩
        have flags := R14.flags_at_400cc4 sf0.prefixMachine sf0.extra.transfers inv0 sel0 ip0
        obtain ⟨selU, keep, dir, cf⟩ := R14.jae_400cc4 m0 sel0 ip0 st
        have taken : e0.after.RIP = 0x400cca := by
          rcases dir with d | d
          · exfalso
            obtain ⟨g, onU⟩ := after_anchor_on inv here on hEq stay selU
              (by rw [d]; exact reached_401174)
            exact not_on_of_all bound_off_401174 (by show e0.after.RIP.toNat = _; rw [d]; rfl) onU
          · exact d
        have c := cf taken
        rw [flags, R14.cmp32_cf, decide_eq_true_eq, setWidth_toNat_of_lt wide] at c
        rw [keep .r14]
        change _ < 0x100011 at c
        omega
      · -- `pop r14` at `0x4057f0`
        obtain ⟨ipN, chain0⟩ := rip_of_on pon
        obtain ⟨h1, e1, w1, rest1, hEq1, inv1, sel1, ip1, chain1, r14eq⟩ :=
          pop_source_src saved inv0 sf0 sel0 (BitVec.eq_of_toNat_eq ipN) chain0 st
        rw [r14eq]
        have len1 : h1.length ≤ n := by rw [hEq1] at len0; simp at len0; omega
        exact ih len1 inv1 (src_prefix sf0 hEq1) _ (here_capture sel1)
          ⟨⟨0x4011a0, 0x4011a3, [0x400020]⟩, by simp [r14Bound],
            by show 0x4011a0 ≤ e1.before.RIP.toNat; rw [ip1]; decide,
            by show e1.before.RIP.toNat ≤ 0x4011a3; rw [ip1]; decide, chain1⟩
    · simp [r14Bound] at pm

/-- `r14 ≤ 0x100010` wherever `r14Bound` is live. -/
theorem r14_le_of_bound_src (saved : PhaseR14SlotSrc) {h s w}
    (inv : Invariant installed h s w) (sf : SourceFacts h s) (sel : Control.selected s)
    (on : ∃ p ∈ r14Bound.live, onSpan h (ThreadContext.capture s) p) :
    (s.regValue .r14).toNat ≤ 0x100010 :=
  bound_le_src saved h.length (Nat.le_refl _) inv sf _ (here_capture sel) on

/-! ## The consumer forms -/

/-- The request body length is at most `0x100010` at `main`'s uses of it: the body wipe
(`0x400dc3`, `0x400dca`), the return from the 0x82 phase (`0x400ecf`), the open arm's exit
(`0x401000`) and the scrub (`0x4010ef`). -/
theorem bodyLength_le_src (saved : PhaseR14SlotSrc) :
    ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      (s.RIP = 0x400dc3 ∨ s.RIP = 0x400dca ∨ s.RIP = 0x400ecf ∨ s.RIP = 0x401000 ∨
        s.RIP = 0x4010ef) →
      (s.regValue .r14).toNat ≤ 0x100010 := by
  intro h s w inv sf sel at_
  apply r14_le_of_bound_src saved inv sf sel
  rcases at_ with ip | ip | ip | ip | ip <;>
    first
    | exact on_bound_main (lo := 0x400d9e) (hi := 0x400e6f) (by simp [r14Bound])
        (by rw [ip]; decide) (by rw [ip]; decide)
    | exact on_bound_main (lo := 0x400e7a) (hi := 0x4010ef) (by simp [r14Bound])
        (by rw [ip]; decide) (by rw [ip]; decide)

/-- The `Tail.BodyLength` form: at `main`'s body wipe `mov %r14,%rdx` (`0x400dca`). -/
theorem bodyLength_at_400dca_src (saved : PhaseR14SlotSrc) :
    ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP = 0x400dca →
      (s.regValue .r14).toNat ≤ 0x100010 :=
  fun inv sf sel ip => bodyLength_le_src saved inv sf sel (.inr (.inl ip))

/-- The scrub length at `0x4010ef`. -/
theorem scrubLength_src (saved : PhaseR14SlotSrc) :
    ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP = 0x4010ef →
      (s.regValue .r14).toNat ≤ 0x100010 :=
  fun inv sf sel ip => bodyLength_le_src saved inv sf sel (.inr (.inr (.inr (.inr ip))))

end Sub.Kept
end ProvableZdr.Gate.Proof
