import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsStateSpans

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Sub.Kept

set_option maxRecDepth 100000

abbrev memcmpChain : List Nat := 0x4031bd :: chain

def failureSources : Row where
  anchors := [.at 0x4011c0 chain, .at 0x401367 chain, .at 0x4013f8 chain, .at 0x4031c5 chain, .at 0x4031f7 chain, .at 0x403200 chain, .at 0x4032b5 chain]
  live := [.at 0x4057dd chain]
  dead := beforeReady.dead

theorem failureSources_closed : failureSources.closed = true := by decide +kernel

def writeResult : Row where
  anchors := [.at 0x400170 [0x4031e9, 0x400020, 0x400dbe]]
  live := [⟨0x4031ee, 0x4031f7, chain⟩]
  regs := [.rax]

theorem writeResult_closed : writeResult.closed = true := by decide +kernel

def closeResult : Row where
  anchors := [.at 0x400234 [0x4032ad, 0x400020, 0x400dbe]]
  live := [⟨0x4032b2, 0x4032b5, chain⟩]
  regs := [.rax]

theorem closeResult_closed : closeResult.closed = true := by decide +kernel

def failureWipe : Row where
  anchors := [.at 0x4013a2 chain]
  live := [⟨0x4013a8, 0x4013f8, chain⟩]

theorem failureWipe_closed : failureWipe.closed = true := by decide +kernel

def headerResult : Row where
  anchors := [.at 0x40678e memcmpChain, .at 0x4067e1 memcmpChain, .at 0x4067d6 memcmpChain]
  live := [⟨0x4031c3, 0x4031c5, chain⟩,
    .at 0x4067d8 memcmpChain,
    ⟨0x4067e3, 0x4067ef, memcmpChain⟩]
  regs := [.rax]

theorem headerResult_closed : headerResult.closed = true := by decide +kernel

def headerMismatch : Row where
  anchors := [.at 0x406771 memcmpChain]
  live := [⟨0x406790, 0x4067d4, memcmpChain⟩,
    ⟨0x4067da, 0x4067e1, memcmpChain⟩]

theorem headerMismatch_closed : headerMismatch.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
