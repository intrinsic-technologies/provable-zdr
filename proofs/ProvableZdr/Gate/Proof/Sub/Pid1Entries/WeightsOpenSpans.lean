import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsFailureSpans

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Sub.Kept

set_option maxRecDepth 100000

def openInputs : Row where
  anchors := [.at 0x400da8 []]
  live := [⟨0x400daf, 0x400dbe, []⟩,
    ⟨0x4011a0, 0x4011c0, chain⟩,
    ⟨0x40133a, 0x401395, chain⟩,
    ⟨0x400014, 0x400020, [0x400dbe]⟩]
  bytes := [(0x4510a0, 0x5510dc)]

theorem openInputs_closed : openInputs.closed = true := by decide +kernel

def openExit : Row where
  anchors := []
  returns := [.at 0x401398 chain]
  live := [⟨0x40139d, 0x4013a2, chain⟩]
  regs := [.rax]

theorem openExit_closed : openExit.closed = true := by decide +kernel

def headerCompare : Row where
  anchors := []
  returns := [.at 0x401398 chain]
  live := [⟨0x40139d, 0x4013a2, chain⟩,
    ⟨0x403111, 0x40311d, chain⟩,
    ⟨0x40312d, 0x4031bd, chain⟩,
    ⟨0x4066d0, 0x406714, [0x40313f, 0x400020, 0x400dbe]⟩,
    ⟨0x406720, 0x40677a, memcmpChain⟩]
  bytes := [(0x4510c0, 0x4511c0), (0x5510d8, 0x5510dc)]
  byHand := [0x406704, 0x406709, 0x40670f]

theorem headerCompare_closed : headerCompare.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
