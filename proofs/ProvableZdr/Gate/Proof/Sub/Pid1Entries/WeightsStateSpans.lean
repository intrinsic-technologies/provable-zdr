import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsResultSpans

/-! # The state byte before and after the final WEIGHTS store

Before the failure epilogue or the nonfinal chunk exit, the only anchor is the
WEIGHTS marker. The tail leading to the READY discriminator can also begin at
the instruction which stores state 3. No file syscall lies on this tail. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Sub.Kept

def beforeReady : Row where
  anchors := [
    .at 0x400da8 []]
  live := [
    ⟨0x400daf, 0x400dbe, []⟩,
    ⟨0x4011a0, 0x4011c0, chain⟩,
    ⟨0x40133a, 0x4013f8, chain⟩,
    ⟨0x403111, 0x4032b5, chain⟩,
    .at 0x4057dd chain,
    ⟨0x400014, 0x400020, [0x400dbe]⟩,
    ⟨0x4066d0, 0x406714, [0x40313f, 0x400020, 0x400dbe]⟩,
    ⟨0x406720, 0x4067ef, [0x4031bd, 0x400020, 0x400dbe]⟩,
    ⟨0x400160, 0x400170, [0x4031e9, 0x400020, 0x400dbe]⟩,
    ⟨0x400220, 0x400234, [0x4032ad, 0x400020, 0x400dbe]⟩,
    ⟨0x406820, 0x40698e, [0x406789, 0x4031bd, 0x400020, 0x400dbe]⟩]
  dead := [0x4011ed, 0x401223, 0x4012a8, 0x4012bf, 0x40145c, 0x401dc0, 0x402a59, 0x402e00, 0x402e16, 0x402e4e, 0x402e6f, 0x402e90, 0x402eb2, 0x402f04, 0x402f18, 0x402f5f, 0x402f6e, 0x402f94, 0x402fa3, 0x402fbd, 0x402fe0, 0x402fef, 0x403015, 0x403024, 0x403037, 0x40305d, 0x403073, 0x403106, 0x403a07, 0x403a4f, 0x4057db, 0x405d80].map (Span.at · chain)

set_option maxRecDepth 100000 in
theorem beforeReady_closed : beforeReady.closed = true := by decide +kernel

def readyTail : Row where
  anchors := [
    .at 0x4032bb chain,
    .at 0x4057dd chain,
    .at 0x403221 chain]
  live := [
    ⟨0x400dc3, 0x400e2a, []⟩,
    ⟨0x402bd8, 0x402bda, chain⟩,
    .at 0x4032c2 chain,
    ⟨0x4057e4, 0x4057f5, chain⟩,
    ⟨0x400047, 0x400082, [0x40003e, 0x400dbe]⟩,
    ⟨0x400025, 0x400046, [0x400dbe]⟩]
  dead := [0x401327, 0x402bd1, 0x4030db, 0x4030e6, 0x40310c, 0x403af8].map (Span.at · chain)

set_option maxRecDepth 100000 in
theorem readyTail_closed : readyTail.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
