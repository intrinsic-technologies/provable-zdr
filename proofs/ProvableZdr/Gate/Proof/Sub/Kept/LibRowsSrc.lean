import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4066d0
import ProvableZdr.Gate.Census.Rows.F4067f0

/-! # The destinations of the session `memset` and `memcpy`

`gate_phase` calls the shared `memset` (`0x4066d0`) and `memcpy` (`0x4067f0`) on the session
twice: `memset(rbx + 0x1030b5, 0, 0x361d)` at `0x402bfc` and `memcpy(rbx + 0x1030a9, src, r14)`
at `0x40309a`. With `rbx = 0x44e040` (`Session.Src.rbx_at`) the destinations are `0x5510f5` and
`0x5510e9`. Four kept-since rows carry them into the callees:
* `setRdiRow`: `rdi` from the `lea` at `0x402bee` to `memset`'s `mov %rdi,%rdx` (`0x4066d3`);
* `setRdxRow`: `rdx` from there through `memset`'s three `rep stos` under the CALL `0x402bfc`;
* `cpyRdiRow`: `rdi` from the `lea` at `0x403090` to `memcpy`'s `mov %rdi,%rax` (`0x4067f0`);
* `cpyRaxRow`: `rax` from there through `memcpy`'s three `rep movs` under the CALL `0x40309a`.
`setRdx_atS` and `cpyRax_atS` read the values off. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
open ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc (ctxOf here_of anchor_step pc_of_at)

/-! ### The rows -/

def setRdiRow : Row where
  anchors := [Span.at 0x402bee]
  live := [⟨0x402bf5, 0x402bfc, []⟩, ⟨0x4066d0, 0x4066d3, [0x402bfc]⟩]
  regs := [.rdi]

def setRdxRow : Row where
  anchors := [Span.at 0x4066d3 [0x402bfc]]
  live := [⟨0x4066d6, 0x40670f, [0x402bfc]⟩]
  regs := [.rdx]

def cpyRdiRow : Row where
  anchors := [Span.at 0x403090]
  live := [⟨0x403097, 0x40309a, []⟩, ⟨0x4067f0, 0x4067f0, [0x40309a]⟩]
  regs := [.rdi]

def cpyRaxRow : Row where
  anchors := [Span.at 0x4067f0 [0x40309a]]
  live := [⟨0x4067f3, 0x40681c, [0x40309a]⟩]
  regs := [.rax]

set_option maxRecDepth 65536

theorem setRdi_closed : setRdiRow.closed = true := by decide +kernel
theorem setRdx_closed : setRdxRow.closed = true := by decide +kernel
theorem cpyRdi_closed : cpyRdiRow.closed = true := by decide +kernel
theorem cpyRax_closed : cpyRaxRow.closed = true := by decide +kernel

theorem setRdi_holdsS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) : setRdiRow.Holds h s :=
  Row.holds_regs_src setRdiRow setRdi_closed (fun _ mem => by simp [setRdiRow] at mem) rfl
    (fun _ mem => by simp [setRdiRow] at mem) inv sf

theorem setRdx_holdsS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) : setRdxRow.Holds h s :=
  Row.holds_regs_src setRdxRow setRdx_closed (fun _ mem => by simp [setRdxRow] at mem) rfl
    (fun _ mem => by simp [setRdxRow] at mem) inv sf

theorem cpyRdi_holdsS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) : cpyRdiRow.Holds h s :=
  Row.holds_regs_src cpyRdiRow cpyRdi_closed (fun _ mem => by simp [cpyRdiRow] at mem) rfl
    (fun _ mem => by simp [cpyRdiRow] at mem) inv sf

theorem cpyRax_holdsS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) : cpyRaxRow.Holds h s :=
  Row.holds_regs_src cpyRaxRow cpyRax_closed (fun _ mem => by simp [cpyRaxRow] at mem) rfl
    (fun _ mem => by simp [cpyRaxRow] at mem) inv sf

/-! ### The values -/

/-- `rdi = 0x5510f5` at a live position of `setRdiRow`. -/
theorem setRdi_atS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ setRdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x5510f5 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := setRdi_holdsS inv sf ctx here on
  rw [regs .rdi (by simp [setRdiRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [setRdiRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at_ : e0.before.RIP = 0x402bee := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x402bee := by rw [at_]; rfl
    have eff := (F4011a0P06.row402bee.step inv0.endpoint.refined.machine sel0 at_ step).1
    have rb : e0.before.regValue .rbx = 0x44e040 :=
      Session.Src.rbx_at _ (Nat.le_refl _) inv0 (src_prefix sf eq) (ctxOf e0.before) (here_of sel0)
        ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide +kernel, by show 0x402bdf ≤ e0.before.RIP.toNat; omega,
          by show e0.before.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    have wr : (ctxOf e0.after).get .rdi =
        (ctxOf e0.before).get .rbx + (0x1030b5 : BitVec 32).signExtend 64 := eff.writes
    change (ctxOf e0.after).get .rdi = _
    rw [wr]
    change e0.before.regValue .rbx + _ = _
    rw [rb]
    decide
  · simp [setRdiRow] at pmem

/-- `rdx = 0x5510f5` at a live position of `setRdxRow`. -/
theorem setRdx_atS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ setRdxRow.live, onSpan h ctx p) : ctx.get .rdx = 0x5510f5 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := setRdx_holdsS inv sf ctx here on
  rw [regs .rdx (by simp [setRdxRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
  · simp only [setRdxRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at_ : e0.before.RIP = 0x4066d3 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x4066d3 := by rw [at_]; rfl
    have eff := (F4066d0.row4066d3.step inv0.endpoint.refined.machine sel0 at_ step).1
    have wr : (ctxOf e0.after).get .rdx = (ctxOf e0.before).get .rdi := eff.writes
    have rd : (ctxOf e0.before).get .rdi = 0x5510f5 :=
      setRdi_atS inv0 (src_prefix sf eq) (here_of sel0)
        ⟨⟨0x4066d0, 0x4066d3, [0x402bfc]⟩, by simp [setRdiRow],
          by change 0x4066d0 ≤ e0.before.RIP.toNat; omega,
          by change e0.before.RIP.toNat ≤ 0x4066d3; omega, chain⟩
    change (ctxOf e0.after).get .rdx = _
    rw [wr, rd]
  · simp [setRdxRow] at pmem

/-- `rdi = 0x5510e9` at a live position of `cpyRdiRow`. -/
theorem cpyRdi_atS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ cpyRdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x5510e9 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := cpyRdi_holdsS inv sf ctx here on
  rw [regs .rdi (by simp [cpyRdiRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [cpyRdiRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at_ : e0.before.RIP = 0x403090 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x403090 := by rw [at_]; rfl
    have eff := (F4011a0P07.row403090.step inv0.endpoint.refined.machine sel0 at_ step).1
    have rb : e0.before.regValue .rbx = 0x44e040 :=
      Session.Src.rbx_at _ (Nat.le_refl _) inv0 (src_prefix sf eq) (ctxOf e0.before) (here_of sel0)
        ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide +kernel, by show 0x402bdf ≤ e0.before.RIP.toNat; omega,
          by show e0.before.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    have wr : (ctxOf e0.after).get .rdi =
        (ctxOf e0.before).get .rbx + (0x1030a9 : BitVec 32).signExtend 64 := eff.writes
    change (ctxOf e0.after).get .rdi = _
    rw [wr]
    change e0.before.regValue .rbx + _ = _
    rw [rb]
    decide
  · simp [cpyRdiRow] at pmem

/-- `rax = 0x5510e9` at a live position of `cpyRaxRow`. -/
theorem cpyRax_atS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ cpyRaxRow.live, onSpan h ctx p) : ctx.get .rax = 0x5510e9 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := cpyRax_holdsS inv sf ctx here on
  rw [regs .rax (by simp [cpyRaxRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
  · simp only [cpyRaxRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have at_ : e0.before.RIP = 0x4067f0 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x4067f0 := by rw [at_]; rfl
    have eff := (F4067f0.row4067f0.step inv0.endpoint.refined.machine sel0 at_ step).1
    have wr : (ctxOf e0.after).get .rax = (ctxOf e0.before).get .rdi := eff.writes
    have rd : (ctxOf e0.before).get .rdi = 0x5510e9 :=
      cpyRdi_atS inv0 (src_prefix sf eq) (here_of sel0)
        ⟨⟨0x4067f0, 0x4067f0, [0x40309a]⟩, by simp [cpyRdiRow],
          by change 0x4067f0 ≤ e0.before.RIP.toNat; omega,
          by change e0.before.RIP.toNat ≤ 0x4067f0; omega, chain⟩
    change (ctxOf e0.after).get .rax = _
    rw [wr, rd]
  · simp [cpyRaxRow] at pmem

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores
