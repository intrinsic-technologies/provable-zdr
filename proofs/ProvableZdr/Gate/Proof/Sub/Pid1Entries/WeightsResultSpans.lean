import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # The WEIGHTS return value from gate_phase to gate_main

Three rows follow the value through the epilogue, the image wipe, and the chunk
wipe. The monitor cannot process another PID-1 call on these rows. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Sub.Kept

abbrev chain : List Nat := [0x400020, 0x400dbe]

def resultRax : Row where
  anchors := [.at 0x4057dd chain, .at 0x402bd8 chain]
  live := [⟨0x4057e4, 0x4057f5, chain⟩, .at 0x402bda chain, ⟨0x400025, 0x40002a, [0x400dbe]⟩]
  dead := [0x4030db, 0x4030e6, 0x40310c].map (Span.at · chain)
  regs := [.rax]

def savedR11 : Row where
  anchors := [.at 0x40002a [0x400dbe]]
  live := [⟨0x40002d, 0x400043, [0x400dbe]⟩, ⟨0x400047, 0x400082, [0x40003e, 0x400dbe]⟩]
  regs := [.r11]

def restoredRax : Row where
  anchors := [.at 0x400043 [0x400dbe]]
  live := [.at 0x400046 [0x400dbe], ⟨0x400dc3, 0x400e1d, []⟩]
  regs := [.rax]

set_option maxRecDepth 100000 in
theorem resultRax_closed : resultRax.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem savedR11_closed : savedR11.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem restoredRax_closed : restoredRax.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
