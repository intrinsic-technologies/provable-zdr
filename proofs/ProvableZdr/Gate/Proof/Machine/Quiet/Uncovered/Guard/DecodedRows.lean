import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Writable
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P07
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W405e70
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W406010
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W406060
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4062b0
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W406310

/-! # The decoder's memory rows

Kept-since rows over PID 1's BSS for the CBOR decoder of `gate_phase`'s ATTEST arm, held from
the source facts (`Row.holds_of_parts`, no `Invariant.sourceFacts`):
* `bufRow`, `lenRow`: `Dec.buf` `[0x447a50, 0x447a58)` from the store at `0x402f1e`, `Dec.len`
  `[0x447a58, 0x447a60)` from `0x402f26`, live through every decoder call up to the last
  struct load (`map_max`, `tstr`, `head`, `take` under any chain, `bstr_max` to `0x406386`);
* `tstrSlice`: `tstr`'s slice registers `rcx`, `rax` from the `lea` at `0x4060d6` through the UTF-8
  check to `0x40628c`;
* `tstrLen`: `tstr`'s result length `[0x447b18, 0x447b20)` with `rax`, `rcx`, from the store at
  `0x40628c` (or `rcx = 0` from `0x4060b0`) to the pointer store `0x4060b2`;
* `bstrPtr`: `bstr_max`'s result pointer `[0x447b10, 0x447b18)` with `rdi`, `rax`, from
  `0x40638d` to the length store `0x406390`;
* `outRow`: the result `[0x447b10, 0x447b20)` from the last result store of `tstr`/`bstr_max`
  through their epilogues to the caller's first load;
* `key1`, `key2`, `docRow`: the result with `rax` (`rsi`) from that load to the uses.
The stores the provenance table cannot bound (`objects402e24` is the whole phase frame) are
`byHand`: they go through `rsi`/`r14` (`Dec`, `0x447a50`) or `rbx` (the result, `0x447b10`),
which `Hand` provides. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace DecProv
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept WriteCensus

/-- `[a, a + n)` lies in the request buffer `[0x44e040, 0x451040)` (gate BSS). -/
def InRequest (a n : Nat) : Prop := 0x44e040 ≤ a ∧ a + n ≤ 0x451040

instance (a n : Nat) : Decidable (InRequest a n) := by unfold InRequest; infer_instance

/-- `gate_phase`'s `Dec` at `0x447a50`: `buf = 0x44e040` and `len ≤ 0x3000`. -/
def DecStruct (st : KernelState) : Prop :=
  memLoad st.external 0x447a50 64 = 0x44e040 ∧ (memLoad st.external 0x447a58 64).toNat ≤ 0x3000

/-! ## The rows -/

def bufRow : Row where
  anchors := [Span.at 0x402f1e]
  live := [⟨0x402f26, 0x402f26, []⟩, ⟨0x402f2e, 0x40304d, []⟩, ⟨0x4062b0, 0x406304, []⟩,
    ⟨0x406060, 0x406299, []⟩, ⟨0x405e70, 0x405ffb, []⟩, ⟨0x406010, 0x40604a, []⟩,
    ⟨0x406310, 0x406346, []⟩, ⟨0x406360, 0x406371, []⟩, ⟨0x406379, 0x406386, []⟩]
  bytes := [(0x447a50, 0x447a58)]
  byHand := [0x4062e4, 0x4062ea, 0x4062ef, 0x4062f7, 0x4062fd, 0x4060a7, 0x4060ad, 0x4060b2,
    0x4060da, 0x40628c, 0x406295, 0x405e96, 0x405f08, 0x40603f]

def lenRow : Row where
  anchors := [Span.at 0x402f26]
  live := [⟨0x402f2e, 0x40304d, []⟩, ⟨0x4062b0, 0x406304, []⟩,
    ⟨0x406060, 0x406299, []⟩, ⟨0x405e70, 0x405ffb, []⟩, ⟨0x406010, 0x40604a, []⟩,
    ⟨0x406310, 0x406346, []⟩, ⟨0x406360, 0x406371, []⟩, ⟨0x406379, 0x406386, []⟩]
  bytes := [(0x447a58, 0x447a60)]
  byHand := [0x4062e4, 0x4062ea, 0x4062ef, 0x4062f7, 0x4062fd, 0x4060a7, 0x4060ad, 0x4060b2,
    0x4060da, 0x40628c, 0x406295, 0x405e96, 0x405f08, 0x40603f]

def tstrLen : Row where
  anchors := [Span.at 0x40628c, Span.at 0x4060b0]
  live := [Span.at 0x406290, Span.at 0x4060b2]
  regs := [.rax, .rcx]
  bytes := [(0x447b18, 0x447b20)]
  byHand := [0x4060b2]

/-- `tstr`'s slice `(rcx, rax) = (buf + pos, n)` from the `lea` at `0x4060d6` through the UTF-8
check to the length store `0x40628c` (registers only). -/
def tstrSlice : Row where
  anchors := [Span.at 0x4060d6]
  live := [⟨0x4060da, 0x406290, []⟩]
  regs := [.rax, .rcx]

def bstrPtr : Row where
  anchors := [Span.at 0x40638d]
  live := [Span.at 0x406390]
  regs := [.rdi, .rax]
  bytes := [(0x447b10, 0x447b18)]
  byHand := [0x406390]

def outRow : Row where
  anchors := [Span.at 0x4060b2, Span.at 0x406390, Span.at 0x406351]
  live := [⟨0x4060b5, 0x4060bd, []⟩, ⟨0x406394, 0x40639b, []⟩, ⟨0x406358, 0x40635f, []⟩,
    Span.at 0x402f89, Span.at 0x40300a, Span.at 0x403052]
  bytes := [(0x447b10, 0x447b20)]

def key1 : Row where
  anchors := [Span.at 0x402f89]
  live := [⟨0x402f91, 0x402fb6, []⟩]
  regs := [.rax]
  bytes := [(0x447b10, 0x447b20)]

def key2 : Row where
  anchors := [Span.at 0x40300a]
  live := [⟨0x403012, 0x403034, []⟩]
  regs := [.rax]
  bytes := [(0x447b10, 0x447b20)]

def docRow : Row where
  anchors := [Span.at 0x403052]
  live := [⟨0x40305a, 0x40309a, []⟩]
  regs := [.rsi]
  bytes := [(0x447b10, 0x447b20)]

/-! ## Closure -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bufRow_closed : bufRow.closed = true := by kept_closed bufRow

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lenRow_closed : lenRow.closed = true := by kept_closed lenRow

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tstrLen_closed : tstrLen.closed = true := by kept_closed tstrLen

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tstrSlice_closed : tstrSlice.closed = true := by kept_closed tstrSlice

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bstrPtr_closed : bstrPtr.closed = true := by kept_closed bstrPtr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem outRow_closed : outRow.closed = true := by kept_closed outRow

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem key1_closed : key1.closed = true := by kept_closed key1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem key2_closed : key2.closed = true := by kept_closed key2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem docRow_closed : docRow.closed = true := by kept_closed docRow

end DecProv
end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
