import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400400
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Census.Rows.F4011a0P19
import ProvableZdr.Gate.Census.Rows.F400400

/-! # The fd loop of `Request::cleanup`: rows, walk and the source-facts invariant

The five kept-since rows of `CleanupRows.lean`, the walk `LoopInv` of `CleanupWalk.lean` and the
checks of `CleanupLoop.lean`, below `Machine/Invariant.lean`. The row values, the steps that read
them (`s_472S`, `s_4a3S`, `s_4b8S`, `s_4e9S`, `s_4ccS`) and the induction (`loop_inv_src`) take
`SourceFacts` (`Row.holds_regs_src`, `Session.Src.rbx_at`, `into_genS`), so `LoopInv` holds at a
state with source facts. The old names (`phaseR14_at`, …, `s_472`, …, `loop_inv`) stay in
`CleanupRows`, `CleanupWalk` and `CleanupLoop`, as the source-facts forms at
`Invariant.sourceFacts`. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
open ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc (ctxOf here_of anchor_step pc_of_at)
open Pid1Entries.Tail (rv rv_add effectAt taken4 taken5 eq_zero_iff sub_eq_zero_iff)

/-! ### The rows -/

def phaseR14Live : List Span := [
  ⟨0x402bee, 0x402d1b, []⟩, ⟨0x4032c7, 0x403415, []⟩, ⟨0x4036a8, 0x40398b, []⟩,
  ⟨0x403a61, 0x403a61, []⟩, ⟨0x405734, 0x4057d3, []⟩, ⟨0x405cea, 0x405d3c, []⟩,
  ⟨0x405d48, 0x405d66, []⟩,
  ⟨0x4066d0, 0x406714, [0x402bfc]⟩, ⟨0x400100, 0x400117, [0x402c16]⟩,
  ⟨0x400100, 0x400117, [0x402c2e]⟩, ⟨0x400100, 0x400117, [0x402c3f]⟩,
  ⟨0x4066d0, 0x406714, [0x402c62]⟩, ⟨0x400160, 0x400170, [0x403379]⟩,
  ⟨0x400220, 0x400234, [0x403409]⟩, ⟨0x400310, 0x40032a, [0x4036db]⟩,
  ⟨0x400200, 0x400216, [0x4037a5]⟩, ⟨0x400220, 0x400234, [0x4037d9]⟩,
  ⟨0x400220, 0x400234, [0x4037fd]⟩, ⟨0x400220, 0x400234, [0x403821]⟩,
  ⟨0x400330, 0x40034b, [0x403849]⟩, ⟨0x400280, 0x400297, [0x403860]⟩,
  ⟨0x400260, 0x400272, [0x403895]⟩, ⟨0x4000c0, 0x4000d0, [0x4038d7]⟩,
  ⟨0x4066d0, 0x406714, [0x40390a]⟩, ⟨0x4000c0, 0x4000d0, [0x403954]⟩,
  ⟨0x4000c0, 0x4000d0, [0x405781]⟩]

def phaseR14Row : Row where
  anchors := [Span.at 0x402be7]
  live := phaseR14Live
  regs := [.r14]

def cleanRdiRow : Row where
  anchors := [Span.at 0x403a61, Span.at 0x4057d3, Span.at 0x405d66]
  live := [⟨0x400400, 0x40040b, []⟩, ⟨0x403a64, 0x403a64, []⟩, ⟨0x4057d6, 0x4057d6, []⟩,
    ⟨0x405d69, 0x405d69, []⟩]
  regs := [.rdi]

def cleanRbpRow : Row where
  anchors := [Span.at 0x40040b]
  live := [⟨0x40040e, 0x400506, []⟩, ⟨0x400280, 0x400297, [0x40041a]⟩,
    ⟨0x400260, 0x400272, [0x400446]⟩, ⟨0x400220, 0x400234, [0x4004c7]⟩]
  regs := [.rbp]

def loopR14Row : Row where
  anchors := [Span.at 0x40045f]
  live := [⟨0x400463, 0x4004f6, []⟩, ⟨0x400220, 0x400234, [0x4004c7]⟩]
  regs := [.r14]

def closeKeepRow : Row where
  anchors := [Span.at 0x4004c7]
  live := [⟨0x4004cc, 0x4004cc, []⟩, ⟨0x400220, 0x400234, [0x4004c7]⟩]
  regs := [.rbx, .r12, .r15]

/-! ### Closure, one kernel check per span of `phaseR14Row` -/

set_option maxRecDepth 65536

theorem pr_l0 : liveOK phaseR14Row ⟨0x402bee, 0x402d1b, []⟩ = true := by decide +kernel
theorem pr_l1 : liveOK phaseR14Row ⟨0x4032c7, 0x403415, []⟩ = true := by decide +kernel
theorem pr_l2 : liveOK phaseR14Row ⟨0x4036a8, 0x40398b, []⟩ = true := by decide +kernel
theorem pr_l3 : liveOK phaseR14Row ⟨0x403a61, 0x403a61, []⟩ = true := by decide +kernel
theorem pr_l4 : liveOK phaseR14Row ⟨0x405734, 0x4057d3, []⟩ = true := by decide +kernel
theorem pr_l5 : liveOK phaseR14Row ⟨0x405cea, 0x405d3c, []⟩ = true := by decide +kernel
theorem pr_l6 : liveOK phaseR14Row ⟨0x405d48, 0x405d66, []⟩ = true := by decide +kernel
theorem pr_l7 : liveOK phaseR14Row ⟨0x4066d0, 0x406714, [0x402bfc]⟩ = true := by decide +kernel
theorem pr_l8 : liveOK phaseR14Row ⟨0x400100, 0x400117, [0x402c16]⟩ = true := by decide +kernel
theorem pr_l9 : liveOK phaseR14Row ⟨0x400100, 0x400117, [0x402c2e]⟩ = true := by decide +kernel
theorem pr_l10 : liveOK phaseR14Row ⟨0x400100, 0x400117, [0x402c3f]⟩ = true := by decide +kernel
theorem pr_l11 : liveOK phaseR14Row ⟨0x4066d0, 0x406714, [0x402c62]⟩ = true := by decide +kernel
theorem pr_l12 : liveOK phaseR14Row ⟨0x400160, 0x400170, [0x403379]⟩ = true := by decide +kernel
theorem pr_l13 : liveOK phaseR14Row ⟨0x400220, 0x400234, [0x403409]⟩ = true := by decide +kernel
theorem pr_l14 : liveOK phaseR14Row ⟨0x400310, 0x40032a, [0x4036db]⟩ = true := by decide +kernel
theorem pr_l15 : liveOK phaseR14Row ⟨0x400200, 0x400216, [0x4037a5]⟩ = true := by decide +kernel
theorem pr_l16 : liveOK phaseR14Row ⟨0x400220, 0x400234, [0x4037d9]⟩ = true := by decide +kernel
theorem pr_l17 : liveOK phaseR14Row ⟨0x400220, 0x400234, [0x4037fd]⟩ = true := by decide +kernel
theorem pr_l18 : liveOK phaseR14Row ⟨0x400220, 0x400234, [0x403821]⟩ = true := by decide +kernel
theorem pr_l19 : liveOK phaseR14Row ⟨0x400330, 0x40034b, [0x403849]⟩ = true := by decide +kernel
theorem pr_l20 : liveOK phaseR14Row ⟨0x400280, 0x400297, [0x403860]⟩ = true := by decide +kernel
theorem pr_l21 : liveOK phaseR14Row ⟨0x400260, 0x400272, [0x403895]⟩ = true := by decide +kernel
theorem pr_l22 : liveOK phaseR14Row ⟨0x4000c0, 0x4000d0, [0x4038d7]⟩ = true := by decide +kernel
theorem pr_l23 : liveOK phaseR14Row ⟨0x4066d0, 0x406714, [0x40390a]⟩ = true := by decide +kernel
theorem pr_l24 : liveOK phaseR14Row ⟨0x4000c0, 0x4000d0, [0x403954]⟩ = true := by decide +kernel
theorem pr_l25 : liveOK phaseR14Row ⟨0x4000c0, 0x4000d0, [0x405781]⟩ = true := by decide +kernel
theorem pr_a : phaseR14Row.anchors.all anchorOK = true := by decide +kernel

theorem phaseR14_closed : phaseR14Row.closed = true := by
  have live : phaseR14Row.live.all (liveOK phaseR14Row) = true := by
    rw [show phaseR14Row.live = phaseR14Live from rfl]
    simp only [phaseR14Live, List.all_cons, List.all_nil, Bool.and_true, pr_l0, pr_l1, pr_l2,
      pr_l3, pr_l4, pr_l5, pr_l6, pr_l7, pr_l8, pr_l9, pr_l10, pr_l11, pr_l12, pr_l13, pr_l14,
      pr_l15, pr_l16, pr_l17, pr_l18, pr_l19, pr_l20, pr_l21, pr_l22, pr_l23, pr_l24, pr_l25]
  unfold Row.closed
  rw [live, pr_a]
  decide

theorem cleanRdi_closed : cleanRdiRow.closed = true := by decide +kernel
theorem cleanRbp_closed : cleanRbpRow.closed = true := by decide +kernel
theorem loopR14_closed : loopR14Row.closed = true := by decide +kernel
theorem closeKeep_closed : closeKeepRow.closed = true := by decide +kernel

/-! ### The values, from the source facts -/

/-- `r14 = 0x451080` at a live position of `phaseR14Row`. -/
theorem phaseR14_at_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ phaseR14Row.live, onSpan h ctx p) : ctx.get .r14 = 0x451080 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_regs_src phaseR14Row phaseR14_closed (fun _ mem => by simp [phaseR14Row] at mem) rfl
    (fun _ mem => by simp [phaseR14Row] at mem) inv sf ctx here on
  rw [regs .r14 (by simp [phaseR14Row])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [phaseR14Row, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at_ : e0.before.RIP = 0x402be7 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x402be7 := by rw [at_]; rfl
    have eff := (F4011a0P06.row402be7.step inv0.endpoint.refined.machine sel0 at_ step).1
    have rb : e0.before.regValue .rbx = 0x44e040 :=
      Session.Src.rbx_at _ (Nat.le_refl _) inv0 (src_prefix sf eq) (ctxOf e0.before)
        (here_of sel0) ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide +kernel,
          by show 0x402bdf ≤ e0.before.RIP.toNat; omega,
          by show e0.before.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    have wr : (ctxOf e0.after).get .r14 =
        (ctxOf e0.before).get .rbx + (0x3040 : BitVec 32).signExtend 64 := eff.writes
    change (ctxOf e0.after).get .r14 = _
    rw [wr]
    change e0.before.regValue .rbx + _ = _
    rw [rb]
    decide
  · simp [phaseR14Row] at pmem

/-- `rdi = 0x451080` at a live position of `cleanRdiRow`. -/
theorem cleanRdi_at_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ cleanRdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x451080 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_regs_src cleanRdiRow cleanRdi_closed (fun _ mem => by simp [cleanRdiRow] at mem) rfl
    (fun _ mem => by simp [cleanRdiRow] at mem) inv sf ctx here on
  rw [regs .rdi (by simp [cleanRdiRow])]
  have step := anchor_step inv eq dec
  have r14 (pc lo hi : Nat) (mem : (⟨lo, hi, []⟩ : Span) ∈ phaseR14Row.live)
      (n : e0.before.RIP.toNat = pc) (l : lo ≤ pc) (r : pc ≤ hi) :
      (ctxOf e0.before).get .r14 = 0x451080 :=
    phaseR14_at_src inv0 (src_prefix sf eq) (here_of sel0) ⟨⟨lo, hi, []⟩, mem,
      by change lo ≤ e0.before.RIP.toNat; omega,
      by change e0.before.RIP.toNat ≤ hi; omega, List.nil_prefix⟩
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [cleanRdiRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    rcases pmem with rfl | rfl | rfl
    · have at_ : e0.before.RIP = 0x403a61 := pc_of_at rfl rfl lo hi
      have n : e0.before.RIP.toNat = 0x403a61 := by rw [at_]; rfl
      have eff := (F4011a0P10.row403a61.step inv0.endpoint.refined.machine sel0 at_ step).1
      have wr : (ctxOf e0.after).get .rdi = (ctxOf e0.before).get .r14 := eff.writes
      change (ctxOf e0.after).get .rdi = _
      rw [wr, r14 0x403a61 0x403a61 0x403a61 (by simp [phaseR14Row, phaseR14Live]) n
        (by decide) (by decide)]
    · have at_ : e0.before.RIP = 0x4057d3 := pc_of_at rfl rfl lo hi
      have n : e0.before.RIP.toNat = 0x4057d3 := by rw [at_]; rfl
      have eff := (F4011a0P18.row4057d3.step inv0.endpoint.refined.machine sel0 at_ step).1
      have wr : (ctxOf e0.after).get .rdi = (ctxOf e0.before).get .r14 := eff.writes
      change (ctxOf e0.after).get .rdi = _
      rw [wr, r14 0x4057d3 0x405734 0x4057d3 (by simp [phaseR14Row, phaseR14Live]) n
        (by decide) (by decide)]
    · have at_ : e0.before.RIP = 0x405d66 := pc_of_at rfl rfl lo hi
      have n : e0.before.RIP.toNat = 0x405d66 := by rw [at_]; rfl
      have eff := (F4011a0P19.row405d66.step inv0.endpoint.refined.machine sel0 at_ step).1
      have wr : (ctxOf e0.after).get .rdi = (ctxOf e0.before).get .r14 := eff.writes
      change (ctxOf e0.after).get .rdi = _
      rw [wr, r14 0x405d66 0x405d48 0x405d66 (by simp [phaseR14Row, phaseR14Live]) n
        (by decide) (by decide)]
  · simp [cleanRdiRow] at pmem

/-- `rbp = 0x451080` at a live position of `cleanRbpRow`. -/
theorem cleanRbp_at_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ cleanRbpRow.live, onSpan h ctx p) : ctx.get .rbp = 0x451080 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_regs_src cleanRbpRow cleanRbp_closed (fun _ mem => by simp [cleanRbpRow] at mem) rfl
    (fun _ mem => by simp [cleanRbpRow] at mem) inv sf ctx here on
  rw [regs .rbp (by simp [cleanRbpRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [cleanRbpRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at_ : e0.before.RIP = 0x40040b := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x40040b := by rw [at_]; rfl
    have eff := (F400400.row40040b.step inv0.endpoint.refined.machine sel0 at_ step).1
    have wr : (ctxOf e0.after).get .rbp = (ctxOf e0.before).get .rdi := eff.writes
    have rd : (ctxOf e0.before).get .rdi = 0x451080 :=
      cleanRdi_at_src inv0 (src_prefix sf eq) (here_of sel0)
        ⟨⟨0x400400, 0x40040b, []⟩, by simp [cleanRdiRow],
          by change 0x400400 ≤ e0.before.RIP.toNat; omega,
          by change e0.before.RIP.toNat ≤ 0x40040b; omega, List.nil_prefix⟩
    change (ctxOf e0.after).get .rbp = _
    rw [wr, rd]
  · simp [cleanRbpRow] at pmem

/-- `rbp = 0x451080` in cleanup's body. -/
theorem rbp_body_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s)
    (lo : 0x40040e ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x400506) :
    s.regValue .rbp = 0x451080 :=
  cleanRbp_at_src inv sf (here_of active) ⟨⟨0x40040e, 0x400506, []⟩, by simp [cleanRbpRow], lo, hi,
    List.nil_prefix⟩

/-- `r14 = 0x451088` at a live position of `loopR14Row`. -/
theorem loopR14_at_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ loopR14Row.live, onSpan h ctx p) : ctx.get .r14 = 0x451088 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_regs_src loopR14Row loopR14_closed (fun _ mem => by simp [loopR14Row] at mem) rfl
    (fun _ mem => by simp [loopR14Row] at mem) inv sf ctx here on
  rw [regs .r14 (by simp [loopR14Row])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [loopR14Row, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at_ : e0.before.RIP = 0x40045f := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x40045f := by rw [at_]; rfl
    have eff := (F400400.row40045f.step inv0.endpoint.refined.machine sel0 at_ step).1
    have wr : (ctxOf e0.after).get .r14 =
        (ctxOf e0.before).get .rbp + (0x8 : BitVec 8).signExtend 64 := eff.writes
    have rb : e0.before.regValue .rbp = 0x451080 := rbp_body_src inv0 (src_prefix sf eq) sel0 (by omega)
      (by omega)
    change (ctxOf e0.after).get .r14 = _
    rw [wr]
    change e0.before.regValue .rbp + _ = _
    rw [rb]
    decide
  · simp [loopR14Row] at pmem

/-- `r14 = 0x451088` in cleanup's fd loop. -/
theorem r14_loop_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s)
    (lo : 0x400463 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4004f6) :
    s.regValue .r14 = 0x451088 :=
  loopR14_at_src inv sf (here_of active) ⟨⟨0x400463, 0x4004f6, []⟩, by simp [loopR14Row], lo, hi,
    List.nil_prefix⟩

namespace Loop

/-! ### Clauses -/

def S0 (x : Nat) : Prop := x = 0 ∨ x = 0x451080 ∨ x = 0x451084 ∨ x = 0x451088
def R12 (x : Nat) : Prop := x = 8 ∨ x = 0xc ∨ x = 0x10
def R15 (x : Nat) : Prop := x = 0x10 ∨ x = 0x14 ∨ x = 0x18

/-- Register shapes of `(rax, rbx, r12, r15)`. -/
inductive Sh
  | s15 | s1215 | base | baseA | baseNZ | baseLo | baseA2 | lea12 | add12 | lea15 | add15
  deriving DecidableEq

def Sh.Fact : Sh → Nat → Nat → Nat → Nat → Prop
  | .s15, _, _, _, q => R15 q
  | .s1215, _, _, p, q => R12 p ∧ R15 q
  | .base, _, b, p, q => S0 b ∧ R12 p ∧ R15 q
  | .baseA, a, b, p, q => S0 b ∧ R12 p ∧ R15 q ∧ S0 a
  | .baseNZ, a, b, p, q =>
      S0 b ∧ R12 p ∧ R15 q ∧ (a = 0x451080 ∨ a = 0x451084 ∨ a = 0x451088)
  | .baseLo, a, b, p, q => S0 b ∧ R12 p ∧ R15 q ∧ (a = 0x451080 ∨ a = 0x451084)
  | .baseA2, a, b, p, q => S0 b ∧ R12 p ∧ R15 q ∧ 0x451080 ≤ a ∧ a ≤ 0x451094 ∧ a % 4 = 0
  | .lea12, _, b, p, q => S0 b ∧ R15 q ∧ (p = 8 ∨ p = 0xc)
  | .add12, a, b, p, q => S0 b ∧ R15 q ∧ (p = 8 ∨ p = 0xc) ∧ a = 0x451080 + p
  | .lea15, _, b, p, q => S0 b ∧ R12 p ∧ (q = 0x10 ∨ q = 0x14)
  | .add15, a, b, p, q => S0 b ∧ R12 p ∧ (q = 0x10 ∨ q = 0x14) ∧ a = 0x451080 + q

/-- A shape at an instruction, or a split on the jump's condition. -/
inductive LJ
  | reg (sh : Sh)
  | jcc (cc : BitVec 4) (t f : Option Sh)
  deriving DecidableEq

def OFact : Option Sh → ThreadContext → Prop
  | none, _ => True
  | some sh, ctx => sh.Fact (rv ctx .rax) (rv ctx .rbx) (rv ctx .r12) (rv ctx .r15)

def LJ.Fact : LJ → ThreadContext → Prop
  | .reg sh, ctx => OFact (some sh) ctx
  | .jcc cc t f, ctx =>
      (Pid1Entries.Taken cc ctx → OFact t ctx) ∧ (¬ Pid1Entries.Taken cc ctx → OFact f ctx)

def table : List (Nat × LJ) := [
  (0x400469, .reg .s15), (0x40046f, .reg .s1215), (0x400472, .reg .s1215),
  (0x400475, .reg .base), (0x400478, .reg .baseA), (0x40047c, .jcc 5 (some .baseA) (some .baseA)),
  (0x40047e, .reg .baseA), (0x400480, .reg .baseLo), (0x400484, .reg .baseA2),
  (0x400487, .reg .baseA2), (0x40048d, .reg .base), (0x400490, .jcc 9 (some .base) (some .base)),
  (0x400492, .reg .base), (0x400495, .reg .baseA), (0x400499, .jcc 4 (some .baseA) (some .baseA)),
  (0x40049b, .reg .baseA), (0x40049e, .reg .baseA), (0x4004a1, .jcc 4 (some .base) (some .baseNZ)),
  (0x4004a3, .reg .baseNZ), (0x4004a6, .jcc 5 (some .baseLo) (some .base)),
  (0x4004a8, .reg .base), (0x4004ac, .jcc 5 (some .lea12) (some .base)), (0x4004ae, .reg .base),
  (0x4004b0, .reg .base), (0x4004b4, .jcc 5 (some .lea15) none), (0x4004b8, .reg .lea12),
  (0x4004bc, .reg .add12), (0x4004c0, .reg .baseA2), (0x4004c2, .reg .baseA2),
  (0x4004c4, .reg .base), (0x4004c7, .reg .base), (0x4004cf, .reg .base), (0x4004d2, .reg .base),
  (0x4004d5, .reg .base), (0x4004d7, .reg .base), (0x4004da, .reg .baseA),
  (0x4004de, .jcc 5 (some .baseA) (some .baseA)), (0x4004e0, .reg .baseA), (0x4004e3, .reg .base),
  (0x4004e7, .jcc 4 none (some .lea15)), (0x4004e9, .reg .lea15), (0x4004ed, .reg .add15),
  (0x4004f1, .reg .baseA2), (0x4004f4, .reg .baseA2)]

def zone : List Nat := table.map Prod.fst

/-- The sources with an ordinary step lemma: the zone without the CALL, and `0x400463`. -/
def stepSrcs : List Nat :=
  [0x400463, 0x400469, 0x40046f, 0x400472, 0x400475, 0x400478, 0x40047c, 0x40047e, 0x400480,
   0x400484, 0x400487, 0x40048d, 0x400490, 0x400492, 0x400495, 0x400499, 0x40049b, 0x40049e,
   0x4004a1, 0x4004a3, 0x4004a6, 0x4004a8, 0x4004ac, 0x4004ae, 0x4004b0, 0x4004b4, 0x4004b8,
   0x4004bc, 0x4004c0, 0x4004c2, 0x4004c4, 0x4004cf, 0x4004d2, 0x4004d5, 0x4004d7, 0x4004da,
   0x4004de, 0x4004e0, 0x4004e3, 0x4004e7, 0x4004e9, 0x4004ed, 0x4004f1, 0x4004f4]

/-- All sources, with the CALL's return point. -/
def srcs : List Nat := 0x4004cc :: stepSrcs

def Clause (pc : Nat) (ctx : ThreadContext) : Prop :=
  match table.lookup pc with
  | none => True
  | some j => j.Fact ctx

end Loop

open Loop

def LoopInv (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → Loop.Clause ctx.RIP.toNat ctx

namespace Loop

/-! ### Small facts -/

theorem source {ctx : ThreadContext} {a : Nat} {j : LJ} (look : table.lookup a = some j)
    (c : Clause a ctx) : j.Fact ctx := by
  unfold Clause at c
  rw [look] at c
  exact c

theorem land {u : KernelState} {next : BitVec 64} (j : LJ) (rip : u.RIP = next)
    (look : table.lookup next.toNat = some j) (fact : j.Fact (ctxOf u)) :
    Clause u.RIP.toNat (ctxOf u) := by
  unfold Clause
  rw [rip, look]
  exact fact

theorem keptR {a : Nat} {assigned : List X86.Syntax.Reg} (spec : RegSpec a assigned)
    {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP.toNat = a) (step : Engine.step P s (.run i) = .next u es)
    (r : X86.Syntax.Reg) (nm : r ∉ assigned) : rv (ctxOf u) r = rv (ctxOf s) r := by
  show (u.regValue r).toNat = (s.regValue r).toNat
  rw [spec inv active pc step r nm]

theorem rv_of {ctx : ThreadContext} {r : X86.Syntax.Reg} {v : BitVec 64} (e : ctx.get r = v) :
    rv ctx r = v.toNat := by
  unfold rv
  rw [e]

theorem zf_false_of_not4 {ctx : ThreadContext} (nt : ¬ Pid1Entries.Taken 4 ctx) :
    (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = false := by
  cases e : (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF with
  | false => rfl
  | true => exact absurd ((taken4 _).mpr e) nt

theorem ne_of_beq_false {x y : BitVec 64} (z : (x - y == 0) = false) : x.toNat ≠ y.toNat := by
  rw [beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at z
  exact fun e => z (BitVec.eq_of_toNat_eq e)

def StepOk (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    Clause a (ctxOf s) → Clause u.RIP.toNat (ctxOf u)


/-- `StepOk` with the source facts of the step's source state. -/
def StepOkS (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    Clause a (ctxOf s) → Clause u.RIP.toNat (ctxOf u)

theorem StepOk.src {a : Nat} (st : StepOk a) : StepOkS a := fun inv _ => st inv

/-! ### Generic steps -/

/-- An instruction that keeps `rbx`, `r12`, `r15` (and `rax` unless it is assigned). -/
theorem keepStep (row : GateEffectSite) {a : Nat} {assigned : List X86.Syntax.Reg}
    (spec : RegSpec a assigned) (next : BitVec 64) (sh tgt : Sh) (j : LJ)
    (rowpc : row.pc.toNat = a := by rfl)
    (look : table.lookup a = some (.reg sh) := by decide)
    (lookN : table.lookup next.toNat = some j := by decide)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (kB : X86.Syntax.Reg.rbx ∉ assigned := by decide)
    (kP : X86.Syntax.Reg.r12 ∉ assigned := by decide)
    (kQ : X86.Syntax.Reg.r15 ∉ assigned := by decide)
    (wk : ∀ x y b p q, sh.Fact x b p q → (X86.Syntax.Reg.rax ∉ assigned → y = x) →
      tgt.Fact y b p q := by
      intro x y b p q f e
      first | exact f | (rw [e (by decide)]; exact f))
    (jOK : ∀ ctx, OFact (some tgt) ctx → j.Fact ctx := by
      first | exact fun _ f => f | exact fun _ f => ⟨fun _ => f, fun _ => f⟩) :
    StepOk a := by
  intro h s w i u es inv active step pc c
  have eff := effectAt row inv active step (BitVec.eq_of_toNat_eq (pc.trans rowpc.symm))
  have fact : OFact (some sh) (ctxOf s) := source look c
  refine land j (eff.rip.trans (rip _)) lookN (jOK _ ?_)
  show tgt.Fact (rv (ctxOf u) .rax) (rv (ctxOf u) .rbx) (rv (ctxOf u) .r12) (rv (ctxOf u) .r15)
  rw [keptR spec inv active pc step .rbx kB, keptR spec inv active pc step .r12 kP,
    keptR spec inv active pc step .r15 kQ]
  exact wk _ _ _ _ _ fact (fun nm => keptR spec inv active pc step .rax nm)

theorem jccStep (f : JumpForm) (a : BitVec 64) (cc : BitVec 4) (t fl : Option Sh)
    (look : table.lookup a.toNat = some (.jcc cc t fl) := by decide)
    (form : (∃ d, f = .jcc8 cc d) ∨ (∃ d, f = .jcc32 cc d) := by
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩)
    (checked : f.check a = true := by decide +kernel)
    (lookT : table.lookup (f.target a).toNat = t.map LJ.reg := by decide)
    (lookF : table.lookup (BitVec.add a (BitVec.ofNat 64 f.length)).toNat =
      fl.map LJ.reg := by decide)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide) : StepOk a.toNat := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have lo : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by rw [at_]; exact range
  obtain ⟨_, _, gpr, target⟩ := Receive.jumpForm_step_exact f inv.endpoint.refined.machine active
    lo.1 lo.2 (by rw [at_]; exact checked) step
  have e : ∀ r, rv (ctxOf u) r = rv (ctxOf s) r := fun r => by
    show (u.regValue r).toNat = (s.regValue r).toNat
    unfold X86.State.regValue
    simp only [gpr]
  have rip : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then f.target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 f.length) := by
    rcases form with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> exact target
  have move : ∀ (o : Option Sh) (x : BitVec 64), u.RIP = x →
      table.lookup x.toNat = o.map LJ.reg → OFact o (ctxOf s) →
      Clause u.RIP.toNat (ctxOf u) := by
    intro o x ux lk fact
    unfold Clause
    rw [ux, lk]
    cases o with
    | none => trivial
    | some sh =>
      show sh.Fact (rv (ctxOf u) .rax) (rv (ctxOf u) .rbx) (rv (ctxOf u) .r12) (rv (ctxOf u) .r15)
      rw [e, e, e, e]
      exact fact
  have fact : LJ.Fact (.jcc cc t fl) (ctxOf s) := source look c
  obtain ⟨cT, cF⟩ := fact
  by_cases tk : Pid1Entries.Taken cc (ctxOf s)
  · have cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true := tk
    rw [cond, at_] at rip
    simp only [↓reduceIte] at rip
    exact move t _ rip lookT (cT tk)
  · have cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
      cases h' : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
      | false => rfl
      | true => exact (tk h').elim
    rw [cond, at_] at rip
    simp only [Bool.false_eq_true, ↓reduceIte] at rip
    exact move fl _ rip lookF (cF tk)

theorem jmpStep (f : JumpForm) (a : BitVec 64) (sh : Sh)
    (look : table.lookup a.toNat = some (.reg sh) := by decide)
    (form : ∃ d, f = .jmp8 d := by exact ⟨_, rfl⟩)
    (checked : f.check a = true := by decide +kernel)
    (lookT : table.lookup (f.target a).toNat = some (.reg sh) := by decide)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide) : StepOk a.toNat := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have lo : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by rw [at_]; exact range
  obtain ⟨_, _, gpr, target⟩ := Receive.jumpForm_step_exact f inv.endpoint.refined.machine active
    lo.1 lo.2 (by rw [at_]; exact checked) step
  have e : ∀ r, rv (ctxOf u) r = rv (ctxOf s) r := fun r => by
    show (u.regValue r).toNat = (s.regValue r).toNat
    unfold X86.State.regValue
    simp only [gpr]
  have rip : u.RIP = f.target s.RIP := by
    obtain ⟨d, rfl⟩ := form
    exact target
  have fact : OFact (some sh) (ctxOf s) := source look c
  unfold Clause
  rw [rip, at_, lookT]
  show sh.Fact (rv (ctxOf u) .rax) (rv (ctxOf u) .rbx) (rv (ctxOf u) .r12) (rv (ctxOf u) .r15)
  rw [e, e, e, e]
  exact fact

/-! ### The steps that move a register -/

theorem s_463 : StepOk 0x400463 := by
  intro h s w i u es inv active step pc _
  have at_ : s.RIP = 0x400463 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row400463 inv active step at_
  have q : (ctxOf u).get .r15 = 0x10 := eff.writes
  have urip : u.RIP = 0x400469 := eff.rip
  refine land (.reg .s15) urip (by decide) ?_
  show R15 (rv (ctxOf u) .r15)
  rw [rv_of q]
  simp [R15]

theorem s_469 : StepOk 0x400469 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400469 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row400469 inv active step at_
  have p : (ctxOf u).get .r12 = 0x8 := eff.writes
  have urip : u.RIP = 0x40046f := eff.rip
  have f : OFact (some .s15) (ctxOf s) := source (j := .reg .s15) (by decide) c
  have kq := keptR RegRows.R400400.reg400469 inv active pc step .r15 (by decide)
  refine land (.reg .s1215) urip (by decide) ?_
  show R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15)
  rw [rv_of p, kq]
  exact ⟨by simp [R12], f⟩

theorem s_472S : StepOkS 0x400472 := by
  intro h s w i u es inv sf active step pc c
  have at_ : s.RIP = 0x400472 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row400472 inv active step at_
  have b : (ctxOf u).get .rbx = (ctxOf s).get .rbp := eff.writes
  have urip : u.RIP = 0x400475 := eff.rip
  have rb : s.regValue .rbp = 0x451080 := rbp_body_src inv sf active (by omega) (by omega)
  have f : OFact (some .s1215) (ctxOf s) := source (j := .reg .s1215) (by decide) c
  have sp : RegSpec 0x400472 [.rbx] := RegRows.R400400.reg400472
  refine land (.reg .base) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15)
  rw [keptR sp inv active pc step .r12 (by decide), keptR sp inv active pc step .r15 (by decide),
    rv_of (b.trans rb)]
  exact ⟨by simp [S0], f⟩

theorem s_480 : StepOk 0x400480 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400480 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row400480 inv active step at_
  have b : (ctxOf u).get .rbx = (ctxOf s).get .rax + (0x4 : BitVec 8).signExtend 64 := eff.writes
  have urip : u.RIP = 0x400484 := eff.rip
  have f : OFact (some .baseLo) (ctxOf s) := source (j := .reg .baseLo) (by decide) c
  obtain ⟨_, fp, fq, fa⟩ := f
  have sp : RegSpec 0x400480 [.rbx] := RegRows.R400400.reg400480
  have b' : rv (ctxOf u) .rbx = rv (ctxOf s) .rax + 4 := rv_add b rfl (by omega)
  refine land (.reg .baseA2) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
    0x451080 ≤ rv (ctxOf u) .rax ∧ rv (ctxOf u) .rax ≤ 0x451094 ∧ rv (ctxOf u) .rax % 4 = 0
  rw [keptR sp inv active pc step .rax (by decide), keptR sp inv active pc step .r12 (by decide),
    keptR sp inv active pc step .r15 (by decide), b']
  exact ⟨by unfold S0; omega, fp, fq, by omega, by omega, by omega⟩

theorem s_49e : StepOk 0x40049e := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x40049e := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row40049e inv active step at_
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rax &&& (ctxOf s).get .rax == 0) := eff.flags.2.2.2.1
  have urip : u.RIP = 0x4004a1 := eff.rip
  have f : OFact (some .baseA) (ctxOf s) := source (j := .reg .baseA) (by decide) c
  obtain ⟨fb, fp, fq, fa⟩ := f
  have sp : RegSpec 0x40049e [] := RegRows.R400400.reg40049e
  have k (r : X86.Syntax.Reg) : rv (ctxOf u) r = rv (ctxOf s) r :=
    keptR sp inv active pc step r (by simp)
  refine land (.jcc 4 (some .base) (some .baseNZ)) urip (by decide) ⟨fun _ => ?_, fun nt => ?_⟩
  · show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15)
    rw [k, k, k]
    exact ⟨fb, fp, fq⟩
  · have z := zf_false_of_not4 nt
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false at z
    rw [zf, BitVec.and_self, beq_eq_false_iff_ne, ne_eq, eq_zero_iff] at z
    show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
      (rv (ctxOf u) .rax = 0x451080 ∨ rv (ctxOf u) .rax = 0x451084 ∨ rv (ctxOf u) .rax = 0x451088)
    rw [k, k, k, k]
    refine ⟨fb, fp, fq, ?_⟩
    unfold S0 at fa
    change ¬ rv (ctxOf s) .rax = 0 at z
    omega

theorem s_4a3S : StepOkS 0x4004a3 := by
  intro h s w i u es inv sf active step pc c
  have at_ : s.RIP = 0x4004a3 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004a3 inv active step at_
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rax - (ctxOf s).get .r14 == 0) := eff.flags.2.2.2.1
  have urip : u.RIP = 0x4004a6 := eff.rip
  have r14 : s.regValue .r14 = 0x451088 := r14_loop_src inv sf active (by omega) (by omega)
  have f : OFact (some .baseNZ) (ctxOf s) := source (j := .reg .baseNZ) (by decide) c
  obtain ⟨fb, fp, fq, fa⟩ := f
  have sp : RegSpec 0x4004a3 [] := RegRows.R400400.reg4004a3
  have k (r : X86.Syntax.Reg) : rv (ctxOf u) r = rv (ctxOf s) r :=
    keptR sp inv active pc step r (by simp)
  refine land (.jcc 5 (some .baseLo) (some .base)) urip (by decide) ⟨fun tk => ?_, fun _ => ?_⟩
  · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
    rw [zf] at z
    have ne := ne_of_beq_false z
    change rv (ctxOf s) .rax ≠ (s.regValue .r14).toNat at ne
    rw [r14] at ne
    show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
      (rv (ctxOf u) .rax = 0x451080 ∨ rv (ctxOf u) .rax = 0x451084)
    rw [k, k, k, k]
    refine ⟨fb, fp, fq, ?_⟩
    change rv (ctxOf s) .rax ≠ 0x451088 at ne
    omega
  · show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15)
    rw [k, k, k]
    exact ⟨fb, fp, fq⟩

theorem s_4a8 : StepOk 0x4004a8 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004a8 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004a8 inv active step at_
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .r12 - (0x10 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have urip : u.RIP = 0x4004ac := eff.rip
  have f : OFact (some .base) (ctxOf s) := source (j := .reg .base) (by decide) c
  obtain ⟨fb, fp, fq⟩ := f
  have sp : RegSpec 0x4004a8 [] := RegRows.R400400.reg4004a8
  have k (r : X86.Syntax.Reg) : rv (ctxOf u) r = rv (ctxOf s) r :=
    keptR sp inv active pc step r (by simp)
  refine land (.jcc 5 (some .lea12) (some .base)) urip (by decide) ⟨fun tk => ?_, fun _ => ?_⟩
  · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
    rw [zf] at z
    have ne := ne_of_beq_false z
    change rv (ctxOf s) .r12 ≠ 0x10 at ne
    show S0 (rv (ctxOf u) .rbx) ∧ R15 (rv (ctxOf u) .r15) ∧
      (rv (ctxOf u) .r12 = 8 ∨ rv (ctxOf u) .r12 = 0xc)
    rw [k, k, k]
    refine ⟨fb, fq, ?_⟩
    unfold R12 at fp
    omega
  · show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15)
    rw [k, k, k]
    exact ⟨fb, fp, fq⟩

/-- `mov %rbx,%rax`. -/
theorem s_475 : StepOk 0x400475 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400475 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row400475 inv active step at_
  have a : (ctxOf u).get .rax = (ctxOf s).get .rbx := eff.writes
  have urip : u.RIP = 0x400478 := eff.rip
  have f : OFact (some .base) (ctxOf s) := source (j := .reg .base) (by decide) c
  obtain ⟨fb, fp, fq⟩ := f
  have sp : RegSpec 0x400475 [.rax] := RegRows.R400400.reg400475
  refine land (.reg .baseA) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
    S0 (rv (ctxOf u) .rax)
  rw [keptR sp inv active pc step .rbx (by decide), keptR sp inv active pc step .r12 (by decide),
    keptR sp inv active pc step .r15 (by decide), rv_of a]
  exact ⟨fb, fp, fq, fb⟩

theorem s_492 : StepOk 0x400492 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400492 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row400492 inv active step at_
  have a : (ctxOf u).get .rax = (ctxOf s).get .rbx := eff.writes
  have urip : u.RIP = 0x400495 := eff.rip
  have f : OFact (some .base) (ctxOf s) := source (j := .reg .base) (by decide) c
  obtain ⟨fb, fp, fq⟩ := f
  have sp : RegSpec 0x400492 [.rax] := RegRows.R400400.reg400492
  refine land (.reg .baseA) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
    S0 (rv (ctxOf u) .rax)
  rw [keptR sp inv active pc step .rbx (by decide), keptR sp inv active pc step .r12 (by decide),
    keptR sp inv active pc step .r15 (by decide), rv_of a]
  exact ⟨fb, fp, fq, fb⟩

theorem s_4d7 : StepOk 0x4004d7 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004d7 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004d7 inv active step at_
  have a : (ctxOf u).get .rax = (ctxOf s).get .rbx := eff.writes
  have urip : u.RIP = 0x4004da := eff.rip
  have f : OFact (some .base) (ctxOf s) := source (j := .reg .base) (by decide) c
  obtain ⟨fb, fp, fq⟩ := f
  have sp : RegSpec 0x4004d7 [.rax] := RegRows.R400400.reg4004d7
  refine land (.reg .baseA) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
    S0 (rv (ctxOf u) .rax)
  rw [keptR sp inv active pc step .rbx (by decide), keptR sp inv active pc step .r12 (by decide),
    keptR sp inv active pc step .r15 (by decide), rv_of a]
  exact ⟨fb, fp, fq, fb⟩

/-- `mov %rax,%rbx`. -/
theorem s_4e0 : StepOk 0x4004e0 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004e0 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004e0 inv active step at_
  have b : (ctxOf u).get .rbx = (ctxOf s).get .rax := eff.writes
  have urip : u.RIP = 0x4004e3 := eff.rip
  have f : OFact (some .baseA) (ctxOf s) := source (j := .reg .baseA) (by decide) c
  obtain ⟨_, fp, fq, fa⟩ := f
  have sp : RegSpec 0x4004e0 [.rbx] := RegRows.R400400.reg4004e0
  refine land (.reg .base) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15)
  rw [keptR sp inv active pc step .r12 (by decide), keptR sp inv active pc step .r15 (by decide),
    rv_of b]
  exact ⟨fa, fp, fq⟩

/-- `xor %ebx,%ebx`. -/
theorem s_4ae : StepOk 0x4004ae := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004ae := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004ae inv active step at_
  have b : (ctxOf u).get .rbx = 0 := by
    have w1 : (ctxOf u).get .rbx = _ := eff.writes
    simpa [show modrmRm (219 : UInt8) = modrmReg 219 by decide] using w1
  have urip : u.RIP = 0x4004b0 := eff.rip
  have f : OFact (some .base) (ctxOf s) := source (j := .reg .base) (by decide) c
  obtain ⟨_, fp, fq⟩ := f
  have sp : RegSpec 0x4004ae [.rbx] := RegRows.R400400.reg4004ae
  refine land (.reg .base) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15)
  rw [keptR sp inv active pc step .r12 (by decide), keptR sp inv active pc step .r15 (by decide),
    rv_of b]
  exact ⟨Or.inl rfl, fp, fq⟩

theorem s_4c0 : StepOk 0x4004c0 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004c0 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004c0 inv active step at_
  have b : (ctxOf u).get .rbx = 0 := by
    have w1 : (ctxOf u).get .rbx = _ := eff.writes
    simpa [show modrmRm (219 : UInt8) = modrmReg 219 by decide] using w1
  have urip : u.RIP = 0x4004c2 := eff.rip
  have f : OFact (some .baseA2) (ctxOf s) := source (j := .reg .baseA2) (by decide) c
  obtain ⟨_, fp, fq, lo, hi, al⟩ := f
  have sp : RegSpec 0x4004c0 [.rbx] := RegRows.R400400.reg4004c0
  refine land (.reg .baseA2) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
    0x451080 ≤ rv (ctxOf u) .rax ∧ rv (ctxOf u) .rax ≤ 0x451094 ∧ rv (ctxOf u) .rax % 4 = 0
  rw [keptR sp inv active pc step .rax (by decide), keptR sp inv active pc step .r12 (by decide),
    keptR sp inv active pc step .r15 (by decide), rv_of b]
  exact ⟨Or.inl rfl, fp, fq, lo, hi, al⟩

/-- `cmp $0x18,%r15` before `jne`. -/
theorem s_4b0 : StepOk 0x4004b0 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004b0 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004b0 inv active step at_
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .r15 - (0x18 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have urip : u.RIP = 0x4004b4 := eff.rip
  have f : OFact (some .base) (ctxOf s) := source (j := .reg .base) (by decide) c
  obtain ⟨fb, fp, fq⟩ := f
  have sp : RegSpec 0x4004b0 [] := RegRows.R400400.reg4004b0
  have k (r : X86.Syntax.Reg) : rv (ctxOf u) r = rv (ctxOf s) r :=
    keptR sp inv active pc step r (by simp)
  refine land (.jcc 5 (some .lea15) none) urip (by decide) ⟨fun tk => ?_, fun _ => trivial⟩
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
  rw [zf] at z
  have ne := ne_of_beq_false z
  change rv (ctxOf s) .r15 ≠ 0x18 at ne
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧
    (rv (ctxOf u) .r15 = 0x10 ∨ rv (ctxOf u) .r15 = 0x14)
  rw [k, k, k]
  refine ⟨fb, fp, ?_⟩
  unfold R15 at fq
  omega

/-- `cmp $0x18,%r15` before `je`. -/
theorem s_4e3 : StepOk 0x4004e3 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004e3 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004e3 inv active step at_
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .r15 - (0x18 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have urip : u.RIP = 0x4004e7 := eff.rip
  have f : OFact (some .base) (ctxOf s) := source (j := .reg .base) (by decide) c
  obtain ⟨fb, fp, fq⟩ := f
  have sp : RegSpec 0x4004e3 [] := RegRows.R400400.reg4004e3
  have k (r : X86.Syntax.Reg) : rv (ctxOf u) r = rv (ctxOf s) r :=
    keptR sp inv active pc step r (by simp)
  refine land (.jcc 4 none (some .lea15)) urip (by decide) ⟨fun _ => trivial, fun nt => ?_⟩
  have z := zf_false_of_not4 nt
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false at z
  rw [zf] at z
  have ne := ne_of_beq_false z
  change rv (ctxOf s) .r15 ≠ 0x18 at ne
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧
    (rv (ctxOf u) .r15 = 0x10 ∨ rv (ctxOf u) .r15 = 0x14)
  rw [k, k, k]
  refine ⟨fb, fp, ?_⟩
  unfold R15 at fq
  omega

/-- `lea (%r12,%rbp),%rax`. -/
theorem s_4b8S : StepOkS 0x4004b8 := by
  intro h s w i u es inv sf active step pc c
  have at_ : s.RIP = 0x4004b8 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004b8 inv active step at_
  have rb : s.regValue .rbp = 0x451080 := rbp_body_src inv sf active (by omega) (by omega)
  have a : (ctxOf u).get .rax = (ctxOf s).get .r12 + (ctxOf s).get .rbp := by
    have w1 : (ctxOf u).get .rax = AddrMode.reg64 12 (attemptState s i.bits) +
        AddrMode.reg64 5 (attemptState s i.bits) + Disp.none.value := by
      have w0 : (ctxOf u).get .rax = _ := eff.writes
      simpa [AddrMode.addr] using w0
    have eb : AddrMode.reg64 12 (attemptState s i.bits) = (ctxOf s).get .r12 := rfl
    have e5 : AddrMode.reg64 5 (attemptState s i.bits) = (ctxOf s).get .rbp := rfl
    have d : Disp.none.value = (0 : BitVec 64) := rfl
    rw [w1, eb, e5, d]
    exact BitVec.add_zero _
  have urip : u.RIP = 0x4004bc := eff.rip
  have f : OFact (some .lea12) (ctxOf s) := source (j := .reg .lea12) (by decide) c
  obtain ⟨fb, fq, fp⟩ := f
  have sp : RegSpec 0x4004b8 [.rax] := RegRows.R400400.reg4004b8
  have a2 : (ctxOf u).get .rax = (ctxOf s).get .r12 + 0x451080 := by
    rw [a]
    change _ + s.regValue .rbp = _
    rw [rb]
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .r12 + 0x451080 := rv_add a2 rfl (by omega)
  refine land (.reg .add12) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R15 (rv (ctxOf u) .r15) ∧
    (rv (ctxOf u) .r12 = 8 ∨ rv (ctxOf u) .r12 = 0xc) ∧ rv (ctxOf u) .rax = 0x451080 + rv (ctxOf u) .r12
  rw [keptR sp inv active pc step .rbx (by decide), keptR sp inv active pc step .r12 (by decide),
    keptR sp inv active pc step .r15 (by decide), a']
  exact ⟨fb, fq, fp, by omega⟩

/-- `lea (%r15,%rbp),%rax`. -/
theorem s_4e9S : StepOkS 0x4004e9 := by
  intro h s w i u es inv sf active step pc c
  have at_ : s.RIP = 0x4004e9 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004e9 inv active step at_
  have rb : s.regValue .rbp = 0x451080 := rbp_body_src inv sf active (by omega) (by omega)
  have a : (ctxOf u).get .rax = (ctxOf s).get .r15 + (ctxOf s).get .rbp := by
    have w1 : (ctxOf u).get .rax = AddrMode.reg64 15 (attemptState s i.bits) +
        AddrMode.reg64 5 (attemptState s i.bits) + Disp.none.value := by
      have w0 : (ctxOf u).get .rax = _ := eff.writes
      simpa [AddrMode.addr] using w0
    have eb : AddrMode.reg64 15 (attemptState s i.bits) = (ctxOf s).get .r15 := rfl
    have e5 : AddrMode.reg64 5 (attemptState s i.bits) = (ctxOf s).get .rbp := rfl
    have d : Disp.none.value = (0 : BitVec 64) := rfl
    rw [w1, eb, e5, d]
    exact BitVec.add_zero _
  have urip : u.RIP = 0x4004ed := eff.rip
  have f : OFact (some .lea15) (ctxOf s) := source (j := .reg .lea15) (by decide) c
  obtain ⟨fb, fp, fq⟩ := f
  have sp : RegSpec 0x4004e9 [.rax] := RegRows.R400400.reg4004e9
  have a2 : (ctxOf u).get .rax = (ctxOf s).get .r15 + 0x451080 := by
    rw [a]
    change _ + s.regValue .rbp = _
    rw [rb]
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .r15 + 0x451080 := rv_add a2 rfl (by omega)
  refine land (.reg .add15) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧
    (rv (ctxOf u) .r15 = 0x10 ∨ rv (ctxOf u) .r15 = 0x14) ∧
    rv (ctxOf u) .rax = 0x451080 + rv (ctxOf u) .r15
  rw [keptR sp inv active pc step .rbx (by decide), keptR sp inv active pc step .r12 (by decide),
    keptR sp inv active pc step .r15 (by decide), a']
  exact ⟨fb, fp, fq, by omega⟩

/-- `add $4,%r12`. -/
theorem s_4bc : StepOk 0x4004bc := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004bc := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004bc inv active step at_
  have p : (ctxOf u).get .r12 = (ctxOf s).get .r12 + (0x4 : BitVec 8).signExtend 64 := eff.writes
  have urip : u.RIP = 0x4004c0 := eff.rip
  have f : OFact (some .add12) (ctxOf s) := source (j := .reg .add12) (by decide) c
  obtain ⟨fb, fq, fp, fa⟩ := f
  have sp : RegSpec 0x4004bc [.r12] := RegRows.R400400.reg4004bc
  have p' : rv (ctxOf u) .r12 = rv (ctxOf s) .r12 + 4 := rv_add p rfl (by omega)
  refine land (.reg .baseA2) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
    0x451080 ≤ rv (ctxOf u) .rax ∧ rv (ctxOf u) .rax ≤ 0x451094 ∧ rv (ctxOf u) .rax % 4 = 0
  rw [keptR sp inv active pc step .rbx (by decide), keptR sp inv active pc step .rax (by decide),
    keptR sp inv active pc step .r15 (by decide), p']
  exact ⟨fb, by unfold R12; omega, fq, by omega, by omega, by omega⟩

/-- `add $4,%r15`. -/
theorem s_4ed : StepOk 0x4004ed := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4004ed := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400400.row4004ed inv active step at_
  have q : (ctxOf u).get .r15 = (ctxOf s).get .r15 + (0x4 : BitVec 8).signExtend 64 := eff.writes
  have urip : u.RIP = 0x4004f1 := eff.rip
  have f : OFact (some .add15) (ctxOf s) := source (j := .reg .add15) (by decide) c
  obtain ⟨fb, fp, fq, fa⟩ := f
  have sp : RegSpec 0x4004ed [.r15] := RegRows.R400400.reg4004ed
  have q' : rv (ctxOf u) .r15 = rv (ctxOf s) .r15 + 4 := rv_add q rfl (by omega)
  refine land (.reg .baseA2) urip (by decide) ?_
  show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15) ∧
    0x451080 ≤ rv (ctxOf u) .rax ∧ rv (ctxOf u) .rax ≤ 0x451094 ∧ rv (ctxOf u) .rax % 4 = 0
  rw [keptR sp inv active pc step .rbx (by decide), keptR sp inv active pc step .rax (by decide),
    keptR sp inv active pc step .r12 (by decide), q']
  exact ⟨fb, fp, by unfold R15; omega, by omega, by omega, by omega⟩

/-! ### Across the `close` call -/

/-- The step from the CALL's return point `0x4004cc`, from the source facts: `rbx`, `r12`, `r15` are the CALL's
(`closeKeepRow`), where the walk held. -/
theorem s_4ccS {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = 0x4004cc)
    (before : ∀ {pre x tail}, h = pre ++ x :: tail → LoopInv x.before) :
    Clause u.RIP.toNat (ctxOf u) := by
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_regs_src closeKeepRow closeKeep_closed (fun _ mem => by simp [closeKeepRow] at mem)
      rfl (fun _ mem => by simp [closeKeepRow] at mem) inv sf (ctxOf s) (here_of active)
      ⟨⟨0x4004cc, 0x4004cc, []⟩, by simp [closeKeepRow],
        by change 0x4004cc ≤ s.RIP.toNat; omega,
        by change s.RIP.toNat ≤ 0x4004cc; omega, List.nil_prefix⟩
  have step0 := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [closeKeepRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at0 : e0.before.RIP = 0x4004c7 := pc_of_at rfl rfl lo hi
    have n0 : e0.before.RIP.toNat = 0x4004c7 := by rw [at0]; rfl
    have c0 : Clause 0x4004c7 (ctxOf e0.before) := by
      have c := before eq (ctxOf e0.before) (Control.activeContext sel0.1 sel0.2)
      rwa [show (ctxOf e0.before).RIP.toNat = 0x4004c7 from n0] at c
    have f : OFact (some .base) (ctxOf e0.before) := source (j := .reg .base) (by decide) c0
    obtain ⟨fb, fp, fq⟩ := f
    have callSp : RegSpec 0x4004c7 [.rsp] := RegRows.R400400.reg4004c7
    have stepSp : RegSpec 0x4004cc [.rdx] := RegRows.R400400.reg4004cc
    have back (r : X86.Syntax.Reg) (mem : r ∈ closeKeepRow.regs)
        (nr : r ∉ [X86.Syntax.Reg.rdx]) (nc : r ∉ [X86.Syntax.Reg.rsp]) :
        rv (ctxOf u) r = rv (ctxOf e0.before) r := by
      rw [keptR stepSp inv active pc step r nr]
      have rr : (ctxOf s).get r = e0.after.regValue r := regs r mem
      show ((ctxOf s).get r).toNat = _
      rw [rr]
      exact keptR callSp inv0 sel0 n0 step0 r nc
    have eff := effectAt F400400.row4004cc inv active step (BitVec.eq_of_toNat_eq pc)
    have urip : u.RIP = 0x4004cf := eff.rip
    refine land (.reg .base) urip (by decide) ?_
    show S0 (rv (ctxOf u) .rbx) ∧ R12 (rv (ctxOf u) .r12) ∧ R15 (rv (ctxOf u) .r15)
    rw [back .rbx (by simp [closeKeepRow]) (by decide) (by decide),
      back .r12 (by simp [closeKeepRow]) (by decide) (by decide),
      back .r15 (by simp [closeKeepRow]) (by decide) (by decide)]
    exact ⟨fb, fp, fq⟩
  · simp [closeKeepRow] at pmem


/-! ### All steps -/

set_option maxHeartbeats 4000000 in
theorem allStepsS : ∀ a ∈ stepSrcs, StepOkS a := by
  simp only [stepSrcs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨s_463.src, s_469.src,
    StepOk.src (keepStep F400400.row40046f RegRows.R400400.reg40046f 0x400472 .s1215 .s1215 (.reg .s1215)),
    s_472S, s_475.src,
    StepOk.src (keepStep F400400.row400478 RegRows.R400400.reg400478 0x40047c .baseA .baseA (.jcc 5 (some .baseA) (some .baseA))),
    StepOk.src (jccStep (.jcc8 5 0x1d) 0x40047c 5 (some .baseA) (some .baseA)),
    StepOk.src (jmpStep (.jmp8 0x60) 0x40047e .baseA), s_480.src,
    StepOk.src (keepStep F400400.row400484 RegRows.R400400.reg400484 0x400487 .baseA2 .baseA2 (.reg .baseA2)),
    StepOk.src (keepStep F400400.row400487 RegRows.R400400.reg400487 0x40048d .baseA2 .base (.reg .base) (wk := fun _ _ _ _ _ f _ => ⟨f.1, f.2.1, f.2.2.1⟩)),
    StepOk.src (keepStep F400400.row40048d RegRows.R400400.reg40048d 0x400490 .base .base (.jcc 9 (some .base) (some .base))),
    StepOk.src (jccStep (.jcc8 9 0x32) 0x400490 9 (some .base) (some .base)), s_492.src,
    StepOk.src (keepStep F400400.row400495 RegRows.R400400.reg400495 0x400499 .baseA .baseA (.jcc 4 (some .baseA) (some .baseA))),
    StepOk.src (jccStep (.jcc8 4 0x45) 0x400499 4 (some .baseA) (some .baseA)),
    StepOk.src (keepStep F400400.row40049b RegRows.R400400.reg40049b 0x40049e .baseA .baseA (.reg .baseA)),
    s_49e.src, StepOk.src (jccStep (.jcc8 4 0x05) 0x4004a1 4 (some .base) (some .baseNZ)), s_4a3S,
    StepOk.src (jccStep (.jcc8 5 0xd8) 0x4004a6 5 (some .baseLo) (some .base)), s_4a8.src,
    StepOk.src (jccStep (.jcc8 5 0x0a) 0x4004ac 5 (some .lea12) (some .base)), s_4ae.src, s_4b0.src,
    StepOk.src (jccStep (.jcc8 5 0x33) 0x4004b4 5 (some .lea15) none), s_4b8S, s_4bc.src, s_4c0.src,
    StepOk.src (jmpStep (.jmp8 0xc0) 0x4004c2 .baseA2),
    StepOk.src (keepStep F400400.row4004c4 RegRows.R400400.reg4004c4 0x4004c7 .base .base (.reg .base)),
    StepOk.src (keepStep F400400.row4004cf RegRows.R400400.reg4004cf 0x4004d2 .base .base (.reg .base)),
    StepOk.src (keepStep F400400.row4004d2 RegRows.R400400.reg4004d2 0x4004d5 .base .base (.reg .base)),
    StepOk.src (keepStep F400400.row4004d5 RegRows.R400400.reg4004d5 0x4004d7 .base .base (.reg .base)),
    s_4d7.src,
    StepOk.src (keepStep F400400.row4004da RegRows.R400400.reg4004da 0x4004de .baseA .baseA (.jcc 5 (some .baseA) (some .baseA))),
    StepOk.src (jccStep (.jcc8 5 0xbb) 0x4004de 5 (some .baseA) (some .baseA)), s_4e0.src,
    s_4e3.src, StepOk.src (jccStep (.jcc8 4 0x0d) 0x4004e7 4 none (some .lea15)), s_4e9S, s_4ed.src,
    StepOk.src (keepStep F400400.row4004f1 RegRows.R400400.reg4004f1 0x4004f4 .baseA2 .baseA2 (.reg .baseA2)),
    StepOk.src (jmpStep (.jmp8 0x8e) 0x4004f4 .baseA2)⟩

/-! ### The invariant -/

set_option maxRecDepth 32768 in
theorem sweep : Census.All.allEntries.all (Pid1Entries.intoOk srcs zone) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem callsChecked : Census.All.allEntries.all (Pid1Entries.callOk zone) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem lists_checked :
    (zone.all fun n => ReleasePC.reached n && decide (n < 0x4011a0)) = true ∧
    ((Coverage.syscallRows.map Prod.fst).all fun n =>
      decide (n + 2 < 2 ^ 64) && (table.lookup (n + 2)).isNone) = true ∧
    table.lookup 0x400000 = none := by
  decide +kernel

theorem clause_completed {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (v : BitVec 64) : Clause (entry.complete v).RIP.toNat (entry.complete v) := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have ok := List.all_eq_true.mp lists_checked.2.1 _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  unfold Clause
  rw [Census.syscallComplete_rip, rip, Pid1Entries.Tail.toNat_add_two, Nat.mod_eq_of_lt ok.1, ok.2]
  trivial

theorem loop_boot {b s} (loaded : sBoot installed gateElf b = some s) : LoopInv s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  intro ctx vis
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  have at_ : (ThreadContext.capture s).RIP.toNat = 0x400000 := by
    change s.RIP.toNat = 0x400000
    rw [bm.entry]
    rfl
  unfold Clause
  rw [at_, lists_checked.2.2]
  trivial

theorem mem_step_srcs {n : Nat} (mem : n ∈ srcs) (ne : n ≠ 0x4004cc) : n ∈ stepSrcs := by
  simp only [srcs, List.mem_cons] at mem
  rcases mem with rfl | m
  · exact absurd rfl ne
  · exact m


section Into
open Pid1Entries (intoOk callOk readCall)

/-- `Pid1Entries.into_gen` from the source facts: the switch bound and the RET alignment come from
the carried stack-switch fact (`PhaseLoops.ret_topS`). -/
theorem into_genS (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : All.allEntries.all (callOk tgts) = true)
    (bounds : ∀ n ∈ tgts, ReleasePC.reached n = true ∧ n < 0x4011a0)
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨
      ∃ f tail, callStack h = f :: tail ∧ readCall f ∧ u.RIP = f.continuation :=
  Pid1Entries.into_genS srcs tgts sweep calls bounds inv sf active step selU target

end Into

end Loop

/-- `LoopInv` from the Pid1Entries.Tail.source facts. -/
theorem loop_inv_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) :
    LoopInv s := by
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s → LoopInv s)
    (fun _ loaded _ => Loop.loop_boot loaded) ?_ inv).1 sf
  intro h e held past w source step sfU
  have sfS : SourceFacts h e.before := src_prefix sfU (tail := []) rfl
  have heldS : LoopInv e.before := held sfS
  have before : ∀ {pre x tail}, h = pre ++ x :: tail → LoopInv x.before :=
    fun split => (past split).1 (src_prefix sfS split)
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases Census.pid1_run_row_or_syscall source active step with
      row | ⟨task, entry, found, phase, _⟩
    · have selU := Pid1Entries.selected_of_row row active
      cases Pid1Entries.visible_selected selU vis
      cases look : Loop.table.lookup u.RIP.toNat with
      | none =>
        show Loop.Clause u.RIP.toNat (ctxOf u)
        unfold Loop.Clause
        rw [look]
        trivial
      | some j =>
        have target : u.RIP.toNat ∈ Loop.zone :=
          List.mem_map.mpr ⟨_, Pid1Entries.Tail.mem_of_lookup look, rfl⟩
        have bounds : ∀ n ∈ Loop.zone, ReleasePC.reached n = true ∧ n < 0x4011a0 := by
          intro n mem
          have ok := List.all_eq_true.mp Loop.lists_checked.1 n mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          exact ok
        rcases Loop.into_genS Loop.srcs Loop.zone Loop.sweep Loop.callsChecked bounds source sfS
            active step selU target with
          src | ⟨f, tail, head, call, landed⟩
        · by_cases sp : s.RIP.toNat = 0x4004cc
          · exact Loop.s_4ccS source sfS active step sp before
          · have c : Loop.Clause s.RIP.toNat (ctxOf s) :=
              heldS (ctxOf s) (Control.activeContext active.1 active.2)
            exact Loop.allStepsS _ (Loop.mem_step_srcs src sp) source sfS active step rfl c
        · exfalso
          rcases Pid1Entries.readCall_continuation (h := h) (by rw [head]; exact List.mem_cons_self)
              call with ⟨_, cont⟩ | ⟨_, cont⟩ <;>
            (rw [landed, cont] at target; exact absurd target (by decide))
    · rw [Pid1Entries.hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := sfS.machine
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact heldS ctx old
    · exact Loop.clause_completed (Sub.Pid1Stack.measured_of_carries mi found carries) v

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores
