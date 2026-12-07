import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedStatements
import ProvableZdr.Gate.Census.Rows.F4011a0P00

/-! # `%r12` is the key slot in the attest retry loop

`lea r12,[rsp+0xf8]` at `0x40143f` sets `%r12 = 0x447ac8`, and nothing in the retry loop
`0x401447..0x401dba` writes it: not the loop's own instructions, not getrandom's wrapper
`0x400140..0x400157`, not memcpy at the save, intoRecord and record CALLs, and not the two P-256
CALLs (`%r12` is callee-saved). `r12Row` keeps it from the `lea` over the loop. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase

def r12Row : Row where
  anchors := [Span.at 0x40143f]
  live := [⟨0x401447, 0x401dba, []⟩, ⟨0x400140, 0x400157, [0x401453]⟩,
    ⟨0x4067f0, 0x40681e, [0x40194a]⟩, ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
    ⟨0x4067f0, 0x40681e, [0x401c08]⟩]
  regs := [.r12]

set_option maxRecDepth 65536

theorem r12_l0 : liveOK r12Row ⟨0x401447, 0x401dba, []⟩ = true := by decide +kernel
theorem r12_l1 : liveOK r12Row ⟨0x400140, 0x400157, [0x401453]⟩ = true := by decide +kernel
theorem r12_l2 : liveOK r12Row ⟨0x4067f0, 0x40681e, [0x40194a]⟩ = true := by decide +kernel
theorem r12_l3 : liveOK r12Row ⟨0x4067f0, 0x40681e, [0x401bed]⟩ = true := by decide +kernel
theorem r12_l4 : liveOK r12Row ⟨0x4067f0, 0x40681e, [0x401c08]⟩ = true := by decide +kernel
theorem r12_a0 : anchorOK (Span.at 0x40143f) = true := by decide +kernel

theorem r12_closed : r12Row.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => by simp [r12Row] at mem, fun p mem => ?_⟩, fun p mem => ?_⟩
  · simp only [r12Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact r12_l0
    · exact r12_l1
    · exact r12_l2
    · exact r12_l3
    · exact r12_l4
  · simp only [r12Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact r12_a0

theorem r12_holds {h s w} (inv : Invariant installed h s w) : r12Row.Holds h s :=
  Row.holds_regs r12Row r12_closed (fun _ mem => by simp [r12Row] at mem) rfl
    (fun _ mem => by simp [r12Row] at mem) inv

/-- `%r12 = 0x447ac8` at a selected PC of the retry loop's own text. -/
theorem r12_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x401447 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x401dba) : s.regValue .r12 = 0x447ac8 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    r12_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_cons_self, lo, hi, List.nil_prefix⟩
  have ip := at_anchor (r := r12Row) rfl rfl anch
  have w := (effectAt Census.F4011a0P00.row40143f inv0 sel0 (anchor_step inv eq dec) ip).writes
  have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
  have r := regs .r12 (by simp [r12Row])
  change s.regValue .r12 = _ at r
  rw [r]
  change e0.after.regValue .r12 = e0.before.regValue .rsp + 0xf8 at w
  rw [w, sp]
  rfl

theorem r12AtCopies : R12AtCopies := by
  intro h s w inv sel pc
  rcases pc with pc | pc <;>
    exact r12_at inv sel (by rw [pc]; decide) (by rw [pc]; decide)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
