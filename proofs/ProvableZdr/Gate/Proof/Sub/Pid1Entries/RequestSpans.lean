import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReqStateRow

/-! # The REQ/END status from the shared phase handler to its caller -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Sub.Kept

abbrev chain : List Nat := [0x400020, 0x400e9d]

def statusRax : Row where
  anchors := [.at 0x4057dd chain, .at 0x4030e0 chain]
  live := [⟨0x4057e4, 0x4057f5, chain⟩, ⟨0x4030e2, 0x40310c, chain⟩,
    ⟨0x400025, 0x40002a, [0x400e9d]⟩]
  dead := [.at 0x4030db chain, .at 0x402bda chain]
  regs := [.rax]

def saved : Row where
  anchors := [.at 0x40002a [0x400e9d]]
  live := [⟨0x40002d, 0x400043, [0x400e9d]⟩, ⟨0x400047, 0x400082, [0x40003e, 0x400e9d]⟩]
  regs := [.r11]

def restored : Row where
  anchors := [.at 0x400043 [0x400e9d]]
  live := [.at 0x400046 [0x400e9d], ⟨0x400ea2, 0x400ea5, []⟩]
  regs := [.rax]

def exits : Row where
  anchors := [.at 0x4011c0 chain, .at 0x4011ed chain, .at 0x401223 chain,
    .at 0x4012a8 chain, .at 0x403106 chain]
  live := [.at 0x4057dd chain]
  dead := State.reqState.dead

/-- Protect the key slots, the received record and its counter before the decrypt call. -/
def inputBytes : List (Nat × Nat) := [(0x451060, 0x5510d8)]

def beforeKind : Row where
  anchors := [.at 0x400e89 []]
  live := [⟨0x400e90, 0x400e97, []⟩]
  regs := [.r12, .r14]
  bytes := inputBytes

def beforeLength : Row where
  anchors := [.at 0x400e97 []]
  live := [.at 0x400e9a []]
  regs := [.rdx, .r14]
  bytes := inputBytes

def head : Row where
  anchors := [.at 0x400e9a []]
  live := [.at 0x400e9d [], ⟨0x400014, 0x400020, [0x400e9d]⟩,
    ⟨0x4011a0, 0x4011c0, chain⟩, .at 0x4011c7 chain]
  regs := [.rdx, .rcx]
  bytes := inputBytes

set_option maxRecDepth 100000
theorem beforeKind_closed : beforeKind.closed = true := by decide +kernel
theorem beforeLength_closed : beforeLength.closed = true := by decide +kernel
theorem head_closed : head.closed = true := by decide +kernel
theorem statusRax_closed : statusRax.closed = true := by decide +kernel
theorem saved_closed : saved.closed = true := by decide +kernel
theorem restored_closed : restored.closed = true := by decide +kernel
theorem exits_closed : exits.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Pid1Entries.Request
