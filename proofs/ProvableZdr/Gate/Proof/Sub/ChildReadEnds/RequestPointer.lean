import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Census.Rows.F4011a0P19

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds.RequestPointer
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs Census Census.Prov Kept
open Kept.PhaseSrc (here_of anchor_step pc_of_at ctxOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The cleanup caller passes the SESSION pipe-pair pointer from R14. These
spans are the three-caller register rows from Kept.LibStores.CleanupRows,
checked here against the source-facts engine for use below the induction. -/
private def phaseR14Row : Row where
  anchors := [Span.at 0x402be7]
  regs := [.r14]
  live := [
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

private def cleanRdiRow : Row where
  anchors := [Span.at 0x403a61, Span.at 0x4057d3, Span.at 0x405d66]
  live := [⟨0x400400, 0x40040e, []⟩, ⟨0x403a64, 0x403a64, []⟩, ⟨0x4057d6, 0x4057d6, []⟩,
    ⟨0x405d69, 0x405d69, []⟩]
  regs := [.rdi]

private theorem phaseR14_closed : phaseR14Row.closed = true := by kept_closed phaseR14Row
private theorem cleanRdi_closed : cleanRdiRow.closed = true := by kept_closed cleanRdiRow

/-- `r14 = 0x451080` at a live position of `phaseR14Row`. -/
private theorem phaseR14_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ phaseR14Row.live, onSpan h ctx p) : ctx.get .r14 = 0x451080 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    phaseR14Row.holds_regs_src phaseR14_closed (by simp [phaseR14Row]) rfl (by simp [phaseR14Row]) inv src ctx here on
  rw [regs .r14 (by simp [phaseR14Row])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [phaseR14Row, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at_ : e0.before.RIP = 0x402be7 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x402be7 := by rw [at_]; rfl
    have eff := (F4011a0P06.row402be7.step inv0.endpoint.refined.machine sel0 at_ step).1
    have rb : e0.before.regValue .rbx = 0x44e040 :=
      Kept.Session.Src.rbx_at _ (Nat.le_refl _) inv0 (Kept.src_prefix src eq) _ (here_of sel0)
        ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide, by change 0x402bdf ≤ e0.before.RIP.toNat; omega,
          by change e0.before.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    have wr : (ctxOf e0.after).get .r14 =
        (ctxOf e0.before).get .rbx + (0x3040 : BitVec 32).signExtend 64 := eff.writes
    change (ctxOf e0.after).get .r14 = _
    rw [wr]
    change e0.before.regValue .rbx + _ = _
    rw [rb]
    decide
  · simp [phaseR14Row] at pmem

/-- `rdi = 0x451080` at a live position of `cleanRdiRow`. -/
private theorem cleanRdi_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ cleanRdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x451080 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    cleanRdiRow.holds_regs_src cleanRdi_closed (by simp [cleanRdiRow]) rfl (by simp [cleanRdiRow]) inv src ctx here on
  rw [regs .rdi (by simp [cleanRdiRow])]
  have step := anchor_step inv eq dec
  have r14 (pc lo hi : Nat) (mem : (⟨lo, hi, []⟩ : Span) ∈ phaseR14Row.live)
      (n : e0.before.RIP.toNat = pc) (l : lo ≤ pc) (r : pc ≤ hi) :
      (ctxOf e0.before).get .r14 = 0x451080 :=
    phaseR14_at inv0 (Kept.src_prefix src eq) (here_of sel0) ⟨⟨lo, hi, []⟩, mem,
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
      rw [wr, r14 0x403a61 0x403a61 0x403a61 (by simp [phaseR14Row]) n
        (by decide) (by decide)]
    · have at_ : e0.before.RIP = 0x4057d3 := pc_of_at rfl rfl lo hi
      have n : e0.before.RIP.toNat = 0x4057d3 := by rw [at_]; rfl
      have eff := (F4011a0P18.row4057d3.step inv0.endpoint.refined.machine sel0 at_ step).1
      have wr : (ctxOf e0.after).get .rdi = (ctxOf e0.before).get .r14 := eff.writes
      change (ctxOf e0.after).get .rdi = _
      rw [wr, r14 0x4057d3 0x405734 0x4057d3 (by simp [phaseR14Row]) n
        (by decide) (by decide)]
    · have at_ : e0.before.RIP = 0x405d66 := pc_of_at rfl rfl lo hi
      have n : e0.before.RIP.toNat = 0x405d66 := by rw [at_]; rfl
      have eff := (F4011a0P19.row405d66.step inv0.endpoint.refined.machine sel0 at_ step).1
      have wr : (ctxOf e0.after).get .rdi = (ctxOf e0.before).get .r14 := eff.writes
      change (ctxOf e0.after).get .rdi = _
      rw [wr, r14 0x405d66 0x405d48 0x405d66 (by simp [phaseR14Row]) n
        (by decide) (by decide)]
  · simp [cleanRdiRow] at pmem

/-- The cleanup PID load uses the start of SESSION's pipe pairs as its base. -/
theorem request_at_load {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40040e) : s.regValue .rdi = 0x451080 :=
  cleanRdi_at inv src (here_of sel) ⟨⟨0x400400,0x40040e,[]⟩, by decide,
    by change 0x400400 ≤ s.RIP.toNat; rw [pc]; decide,
    by change s.RIP.toNat ≤ 0x40040e; rw [pc]; decide, List.nil_prefix⟩

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds.RequestPointer
