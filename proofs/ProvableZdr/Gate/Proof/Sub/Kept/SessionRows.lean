import ProvableZdr.Gate.Proof.Sub.Kept.Engine

/-! # `gate_phase`'s session pointer `rbx`

`gate_phase` keeps the session pointer `0x44e040` in `rbx` from `0x4011b1` (`mov %rdi,%rbx`) to
the stores of the scrub, chunk and seal arms and to the attest encoder's load `0x402eb8`.
`rbxRow` is the backward closure of those PCs. Six cbor and libc callees save `rbx` with
`push %rbx` and restore it with `pop %rbx`; their pops are anchors, at the call chains that reach
them, and the saved words are the slot rows of `SessionSlots`. The closure was generated
offline and is checked here one span at a time. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.Session
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

/-! ### The row -/

def rbxLive : List Span := [
  ⟨0x4011b4, 0x40122f, []⟩,
  ⟨0x4012ad, 0x4012e7, []⟩,
  ⟨0x40133a, 0x4013a2, []⟩,
  ⟨0x4013fd, 0x401dba, []⟩,
  ⟨0x401dc5, 0x402bd1, []⟩,
  ⟨0x402bdf, 0x4030d6, []⟩,
  ⟨0x403111, 0x4032bb, []⟩,
  ⟨0x4032c7, 0x4033f6, []⟩,
  ⟨0x40341a, 0x4036a3, []⟩,
  ⟨0x403afd, 0x40443f, []⟩,
  ⟨0x4046bb, 0x40570e, []⟩,
  ⟨0x4057f6, 0x405ce5, []⟩,
  ⟨0x400140, 0x400157, [0x401453]⟩,
  ⟨0x4067f0, 0x40681e, [0x40194a]⟩,
  ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
  ⟨0x4067f0, 0x40681e, [0x401c08]⟩,
  ⟨0x4067f0, 0x40681e, [0x401f30]⟩,
  ⟨0x4067f0, 0x40681e, [0x40267c]⟩,
  ⟨0x4066d0, 0x406714, [0x402bfc]⟩,
  ⟨0x400100, 0x400117, [0x402c16]⟩,
  ⟨0x400100, 0x400117, [0x402c2e]⟩,
  ⟨0x400100, 0x400117, [0x402c3f]⟩,
  ⟨0x4066d0, 0x406714, [0x402c62]⟩,
  ⟨0x4067f0, 0x40681e, [0x402d35]⟩,
  ⟨0x4066d0, 0x406714, [0x402d90]⟩,
  ⟨0x4063b0, 0x4063b6, [0x402df9]⟩,
  ⟨0x406401, 0x406407, [0x402df9]⟩,
  ⟨0x4063b0, 0x4063b6, [0x402e47]⟩,
  ⟨0x406401, 0x406407, [0x402e47]⟩,
  ⟨0x406520, 0x406526, [0x402e68]⟩,
  ⟨0x406571, 0x406577, [0x402e68]⟩,
  ⟨0x4063b0, 0x4063b6, [0x402e89]⟩,
  ⟨0x406401, 0x406407, [0x402e89]⟩,
  ⟨0x406520, 0x406526, [0x402eab]⟩,
  ⟨0x406571, 0x406577, [0x402eab]⟩,
  ⟨0x4000e0, 0x4000f8, [0x402efc]⟩,
  ⟨0x4062b0, 0x4062b0, [0x402f52]⟩,
  ⟨0x4062f6, 0x4062f6, [0x402f52]⟩,
  ⟨0x406304, 0x406304, [0x402f52]⟩,
  ⟨0x406060, 0x406063, [0x402f84]⟩,
  ⟨0x4060ba, 0x4060bd, [0x402f84]⟩,
  ⟨0x4062b0, 0x4062b0, [0x402fd3]⟩,
  ⟨0x4062f6, 0x4062f6, [0x402fd3]⟩,
  ⟨0x406304, 0x406304, [0x402fd3]⟩,
  ⟨0x406060, 0x406063, [0x403005]⟩,
  ⟨0x4060ba, 0x4060bd, [0x403005]⟩,
  ⟨0x406310, 0x406312, [0x40304d]⟩,
  ⟨0x40635d, 0x40635f, [0x40304d]⟩,
  ⟨0x406399, 0x40639b, [0x40304d]⟩,
  ⟨0x4067f0, 0x40681e, [0x40309a]⟩,
  ⟨0x4066d0, 0x406714, [0x40313f]⟩,
  ⟨0x406720, 0x40672a, [0x4031bd]⟩,
  ⟨0x4067e8, 0x4067ef, [0x4031bd]⟩,
  ⟨0x400160, 0x400170, [0x4031e9]⟩,
  ⟨0x400220, 0x400234, [0x4032ad]⟩,
  ⟨0x400160, 0x400170, [0x403379]⟩,
  ⟨0x4067f0, 0x40681e, [0x40342c]⟩,
  ⟨0x4067f0, 0x40681e, [0x403444]⟩,
  ⟨0x4065d0, 0x4066c6, [0x404c69]⟩,
  ⟨0x403400, 0x403415, []⟩,
  ⟨0x4036a8, 0x40380b, []⟩,
  ⟨0x400220, 0x400234, [0x403409]⟩,
  ⟨0x400310, 0x40032a, [0x4036db]⟩,
  ⟨0x400200, 0x400216, [0x4037a5]⟩,
  ⟨0x400220, 0x400234, [0x4037d9]⟩,
  ⟨0x400220, 0x400234, [0x4037fd]⟩]

def rbxRow : Row where
  anchors := [Span.at 0x4011b1 [], Span.at 0x4060b9 [0x402f84], Span.at 0x4060b9 [0x403005],
      Span.at 0x4062f5 [0x402f52], Span.at 0x4062f5 [0x402fd3], Span.at 0x406303 [0x402f52],
      Span.at 0x406303 [0x402fd3], Span.at 0x40635c [0x40304d], Span.at 0x406398 [0x40304d],
      Span.at 0x406400 [0x402df9], Span.at 0x406400 [0x402e47], Span.at 0x406400 [0x402e89],
      Span.at 0x406570 [0x402e68], Span.at 0x406570 [0x402eab], Span.at 0x4067e7 [0x4031bd]]
  live := rbxLive
  regs := [.rbx]

/-! ### Closure, one kernel check per span -/

set_option maxRecDepth 65536

theorem rbx_l0 : liveOK rbxRow ⟨0x4011b4, 0x40122f, []⟩ = true := by decide +kernel
theorem rbx_l1 : liveOK rbxRow ⟨0x4012ad, 0x4012e7, []⟩ = true := by decide +kernel
theorem rbx_l2 : liveOK rbxRow ⟨0x40133a, 0x4013a2, []⟩ = true := by decide +kernel
theorem rbx_l3 : liveOK rbxRow ⟨0x4013fd, 0x401dba, []⟩ = true := by decide +kernel
theorem rbx_l4 : liveOK rbxRow ⟨0x401dc5, 0x402bd1, []⟩ = true := by decide +kernel
theorem rbx_l5 : liveOK rbxRow ⟨0x402bdf, 0x4030d6, []⟩ = true := by decide +kernel
theorem rbx_l6 : liveOK rbxRow ⟨0x403111, 0x4032bb, []⟩ = true := by decide +kernel
theorem rbx_l7 : liveOK rbxRow ⟨0x4032c7, 0x4033f6, []⟩ = true := by decide +kernel
theorem rbx_l8 : liveOK rbxRow ⟨0x40341a, 0x4036a3, []⟩ = true := by decide +kernel
theorem rbx_l9 : liveOK rbxRow ⟨0x403afd, 0x40443f, []⟩ = true := by decide +kernel
theorem rbx_l10 : liveOK rbxRow ⟨0x4046bb, 0x40570e, []⟩ = true := by decide +kernel
theorem rbx_l11 : liveOK rbxRow ⟨0x4057f6, 0x405ce5, []⟩ = true := by decide +kernel
theorem rbx_l12 : liveOK rbxRow ⟨0x400140, 0x400157, [0x401453]⟩ = true := by decide +kernel
theorem rbx_l13 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x40194a]⟩ = true := by decide +kernel
theorem rbx_l14 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x401bed]⟩ = true := by decide +kernel
theorem rbx_l15 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x401c08]⟩ = true := by decide +kernel
theorem rbx_l16 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x401f30]⟩ = true := by decide +kernel
theorem rbx_l17 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x40267c]⟩ = true := by decide +kernel
theorem rbx_l18 : liveOK rbxRow ⟨0x4066d0, 0x406714, [0x402bfc]⟩ = true := by decide +kernel
theorem rbx_l19 : liveOK rbxRow ⟨0x400100, 0x400117, [0x402c16]⟩ = true := by decide +kernel
theorem rbx_l20 : liveOK rbxRow ⟨0x400100, 0x400117, [0x402c2e]⟩ = true := by decide +kernel
theorem rbx_l21 : liveOK rbxRow ⟨0x400100, 0x400117, [0x402c3f]⟩ = true := by decide +kernel
theorem rbx_l22 : liveOK rbxRow ⟨0x4066d0, 0x406714, [0x402c62]⟩ = true := by decide +kernel
theorem rbx_l23 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x402d35]⟩ = true := by decide +kernel
theorem rbx_l24 : liveOK rbxRow ⟨0x4066d0, 0x406714, [0x402d90]⟩ = true := by decide +kernel
theorem rbx_l25 : liveOK rbxRow ⟨0x4063b0, 0x4063b6, [0x402df9]⟩ = true := by decide +kernel
theorem rbx_l26 : liveOK rbxRow ⟨0x406401, 0x406407, [0x402df9]⟩ = true := by decide +kernel
theorem rbx_l27 : liveOK rbxRow ⟨0x4063b0, 0x4063b6, [0x402e47]⟩ = true := by decide +kernel
theorem rbx_l28 : liveOK rbxRow ⟨0x406401, 0x406407, [0x402e47]⟩ = true := by decide +kernel
theorem rbx_l29 : liveOK rbxRow ⟨0x406520, 0x406526, [0x402e68]⟩ = true := by decide +kernel
theorem rbx_l30 : liveOK rbxRow ⟨0x406571, 0x406577, [0x402e68]⟩ = true := by decide +kernel
theorem rbx_l31 : liveOK rbxRow ⟨0x4063b0, 0x4063b6, [0x402e89]⟩ = true := by decide +kernel
theorem rbx_l32 : liveOK rbxRow ⟨0x406401, 0x406407, [0x402e89]⟩ = true := by decide +kernel
theorem rbx_l33 : liveOK rbxRow ⟨0x406520, 0x406526, [0x402eab]⟩ = true := by decide +kernel
theorem rbx_l34 : liveOK rbxRow ⟨0x406571, 0x406577, [0x402eab]⟩ = true := by decide +kernel
theorem rbx_l35 : liveOK rbxRow ⟨0x4000e0, 0x4000f8, [0x402efc]⟩ = true := by decide +kernel
theorem rbx_l36 : liveOK rbxRow ⟨0x4062b0, 0x4062b0, [0x402f52]⟩ = true := by decide +kernel
theorem rbx_l37 : liveOK rbxRow ⟨0x4062f6, 0x4062f6, [0x402f52]⟩ = true := by decide +kernel
theorem rbx_l38 : liveOK rbxRow ⟨0x406304, 0x406304, [0x402f52]⟩ = true := by decide +kernel
theorem rbx_l39 : liveOK rbxRow ⟨0x406060, 0x406063, [0x402f84]⟩ = true := by decide +kernel
theorem rbx_l40 : liveOK rbxRow ⟨0x4060ba, 0x4060bd, [0x402f84]⟩ = true := by decide +kernel
theorem rbx_l41 : liveOK rbxRow ⟨0x4062b0, 0x4062b0, [0x402fd3]⟩ = true := by decide +kernel
theorem rbx_l42 : liveOK rbxRow ⟨0x4062f6, 0x4062f6, [0x402fd3]⟩ = true := by decide +kernel
theorem rbx_l43 : liveOK rbxRow ⟨0x406304, 0x406304, [0x402fd3]⟩ = true := by decide +kernel
theorem rbx_l44 : liveOK rbxRow ⟨0x406060, 0x406063, [0x403005]⟩ = true := by decide +kernel
theorem rbx_l45 : liveOK rbxRow ⟨0x4060ba, 0x4060bd, [0x403005]⟩ = true := by decide +kernel
theorem rbx_l46 : liveOK rbxRow ⟨0x406310, 0x406312, [0x40304d]⟩ = true := by decide +kernel
theorem rbx_l47 : liveOK rbxRow ⟨0x40635d, 0x40635f, [0x40304d]⟩ = true := by decide +kernel
theorem rbx_l48 : liveOK rbxRow ⟨0x406399, 0x40639b, [0x40304d]⟩ = true := by decide +kernel
theorem rbx_l49 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x40309a]⟩ = true := by decide +kernel
theorem rbx_l50 : liveOK rbxRow ⟨0x4066d0, 0x406714, [0x40313f]⟩ = true := by decide +kernel
theorem rbx_l51 : liveOK rbxRow ⟨0x406720, 0x40672a, [0x4031bd]⟩ = true := by decide +kernel
theorem rbx_l52 : liveOK rbxRow ⟨0x4067e8, 0x4067ef, [0x4031bd]⟩ = true := by decide +kernel
theorem rbx_l53 : liveOK rbxRow ⟨0x400160, 0x400170, [0x4031e9]⟩ = true := by decide +kernel
theorem rbx_l54 : liveOK rbxRow ⟨0x400220, 0x400234, [0x4032ad]⟩ = true := by decide +kernel
theorem rbx_l55 : liveOK rbxRow ⟨0x400160, 0x400170, [0x403379]⟩ = true := by decide +kernel
theorem rbx_l56 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x40342c]⟩ = true := by decide +kernel
theorem rbx_l57 : liveOK rbxRow ⟨0x4067f0, 0x40681e, [0x403444]⟩ = true := by decide +kernel
theorem rbx_l58 : liveOK rbxRow ⟨0x4065d0, 0x4066c6, [0x404c69]⟩ = true := by decide +kernel
theorem rbx_l59 : liveOK rbxRow ⟨0x403400, 0x403415, []⟩ = true := by decide +kernel
theorem rbx_l60 : liveOK rbxRow ⟨0x4036a8, 0x40380b, []⟩ = true := by decide +kernel
theorem rbx_l61 : liveOK rbxRow ⟨0x400220, 0x400234, [0x403409]⟩ = true := by decide +kernel
theorem rbx_l62 : liveOK rbxRow ⟨0x400310, 0x40032a, [0x4036db]⟩ = true := by decide +kernel
theorem rbx_l63 : liveOK rbxRow ⟨0x400200, 0x400216, [0x4037a5]⟩ = true := by decide +kernel
theorem rbx_l64 : liveOK rbxRow ⟨0x400220, 0x400234, [0x4037d9]⟩ = true := by decide +kernel
theorem rbx_l65 : liveOK rbxRow ⟨0x400220, 0x400234, [0x4037fd]⟩ = true := by decide +kernel
theorem rbx_a : rbxRow.anchors.all anchorOK = true := by decide +kernel

theorem rbx_live : rbxRow.live.all (liveOK rbxRow) = true := by
  rw [show rbxRow.live = rbxLive from rfl]
  simp only [rbxLive, List.all_cons, List.all_nil, Bool.and_true,
    rbx_l0, rbx_l1, rbx_l2, rbx_l3, rbx_l4, rbx_l5, rbx_l6, rbx_l7, rbx_l8, rbx_l9, rbx_l10,
        rbx_l11, rbx_l12, rbx_l13, rbx_l14, rbx_l15, rbx_l16, rbx_l17, rbx_l18, rbx_l19, rbx_l20,
        rbx_l21, rbx_l22, rbx_l23, rbx_l24, rbx_l25, rbx_l26, rbx_l27, rbx_l28, rbx_l29, rbx_l30,
        rbx_l31, rbx_l32, rbx_l33, rbx_l34, rbx_l35, rbx_l36, rbx_l37, rbx_l38, rbx_l39, rbx_l40,
        rbx_l41, rbx_l42, rbx_l43, rbx_l44, rbx_l45, rbx_l46, rbx_l47, rbx_l48, rbx_l49, rbx_l50,
        rbx_l51, rbx_l52, rbx_l53, rbx_l54, rbx_l55, rbx_l56, rbx_l57, rbx_l58,
        rbx_l59, rbx_l60, rbx_l61, rbx_l62, rbx_l63, rbx_l64, rbx_l65]

theorem rbx_closed : rbxRow.closed = true := by
  unfold Row.closed
  rw [rbx_live, rbx_a]
  decide

end ProvableZdr.Gate.Proof.Sub.Kept.Session
