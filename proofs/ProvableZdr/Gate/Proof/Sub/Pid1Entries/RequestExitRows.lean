import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestSpans

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Sub.Kept

def openStatus : Row where
  anchors := []
  returns := [.at 0x401256 chain]
  live := [⟨0x40125b,0x40125d,chain⟩]
  regs := [.rax]

def openWipe : Row where
  anchors := [.at 0x40125d chain]
  live := [⟨0x401263,0x4012a8,chain⟩]

def endCheck : Row where
  anchors := []
  returns := [.at 0x401256 chain]
  live := [⟨0x40125b,0x40125d,chain⟩, ⟨0x4030e0,0x403106,chain⟩]
  regs := [.r13,.r14]
  bytes := [(0x4510c8,0x4510cb)]

set_option maxRecDepth 100000
theorem openStatus_closed : openStatus.closed = true := by decide +kernel
theorem openWipe_closed : openWipe.closed = true := by decide +kernel
theorem endCheck_closed : endCheck.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Pid1Entries.Request
