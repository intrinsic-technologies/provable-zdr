import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MemcpyStatement
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # The rows of the document exit

From the document memcpy's RET to `gate_main`'s `0x400d4d`:
* `docRow`: from memcpy's RET (`0x40681e` under `0x40309a`) through the zero loop to `0x4030d8`,
  `r14` (the size) and the record body `[0x5510e9, 0x554723)` are kept;
* `exitRow`: from `0x4030d8` (`rax = r14`) or `0x4057dd` (`rax = -1`) through the shared epilogue
  and `record_phase` up to `0x40002a`, `rax` and the body are kept. The other arms' exits into
  the epilogue are dead under the ATTEST chain (`ArmExitsNever`);
* `r11Row`: from `0x40002a` (`r11 = rax`) through the stack wipe and `wipe_images` to `0x400043`;
* `retRow`: from `0x400043` (`rax = r11`) through `record_phase`'s RET to `0x400d4d`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser Sub.Kept

def docRow : Row where
  anchors := [Span.at 0x40681e (0x40309a :: ch)]
  live := [⟨0x4030a0, 0x4030d8, ch⟩]
  regs := [.r14]
  bytes := [(0x5510e9, 0x554723)]
  byHand := [0x4030a5, 0x4030aa, 0x4030af, 0x4030b4, 0x4030b9, 0x4030be, 0x4030c3, 0x4030c8]

def exitRow : Row where
  anchors := [Span.at 0x4030d8 ch, Span.at 0x4057dd ch]
  live := [⟨0x4030db, 0x4030db, ch⟩, ⟨0x4057e4, 0x4057f5, ch⟩, ⟨0x400025, 0x40002a, [0x400d48]⟩]
  dead := [⟨0x402bd8, 0x402bda, ch⟩, ⟨0x4030e0, 0x40310c, ch⟩]
  regs := [.rax]
  bytes := [(0x5510e9, 0x554723)]

def r11Row : Row where
  anchors := [Span.at 0x40002a [0x400d48]]
  live := [⟨0x40002d, 0x400043, [0x400d48]⟩, ⟨0x400047, 0x400082, [0x40003e, 0x400d48]⟩]
  regs := [.r11]
  bytes := [(0x5510e9, 0x554723)]

def retRow : Row where
  anchors := [Span.at 0x400043 [0x400d48]]
  live := [⟨0x400046, 0x400046, [0x400d48]⟩, ⟨0x400d4d, 0x400d4d, []⟩]
  regs := [.rax]
  bytes := [(0x5510e9, 0x554723)]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem doc_closed : docRow.closed = true := by kept_closed docRow
theorem exit_closed : exitRow.closed = true := by kept_closed exitRow
theorem r11_closed : r11Row.closed = true := by kept_closed r11Row
theorem ret_closed : retRow.closed = true := by kept_closed retRow

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
