import ProvableZdr.Gate.Proof.Sub.Kept.Check

/-! # Kept-since rows for the crypto CALL output registers

Rows for `Sub.Pid1Stack.cryptoOutputRegisters`, in the row format of `Sub/Kept/Row.lean`. The anchor
is the instruction that sets the register (or the `jae` that bounds it, or a copy `mov`). The live
spans run from the next instruction to the CALL's predecessor, or to the copy that reads the
register. No row contains a crypto CALL: the last step, from the predecessor to the CALL, is taken
by hand (`CryptoSteps.ctx_of_pred`). `rbx_403764` carries `rbx` one instruction past the clock
branch, where `Control.DispatcherFrame.clockSession` gives it. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.CryptoRows
open Sub.Kept

def r14_401256 : Row where
  anchors := [Span.at 0x40122f]
  live := [⟨0x401236, 0x401250, []⟩]
  regs := [.r14]

def r8_401256 : Row where
  anchors := [Span.at 0x401250]
  live := [⟨0x401253, 0x401253, []⟩]
  regs := [.r8]

def r15_401256 : Row where
  anchors := [Span.at 0x401219]
  live := [⟨0x40121f, 0x401253, []⟩]
  regs := [.r15]

def r14_401398 : Row where
  anchors := [Span.at 0x40136d]
  live := [⟨0x401374, 0x401392, []⟩]
  regs := [.r14]

def r8_401398 : Row where
  anchors := [Span.at 0x401392]
  live := [⟨0x401395, 0x401395, []⟩]
  regs := [.r8]

def rcx_401398 : Row where
  anchors := [Span.at 0x401341]
  live := [⟨0x401347, 0x401383, []⟩]
  regs := [.rcx]

def r9_401398 : Row where
  anchors := [Span.at 0x401383]
  live := [⟨0x401386, 0x401395, []⟩]
  regs := [.r9]

def r8_401319 : Row where
  anchors := [Span.at 0x4012e0]
  live := [⟨0x4012e7, 0x401312, []⟩]
  regs := [.r8]

def r8_404d4c : Row where
  anchors := [Span.at 0x404d37]
  live := [⟨0x404d3f, 0x404d4a, []⟩]
  regs := [.r8]

def r9_404d4c : Row where
  anchors := [Span.at 0x404d44]
  live := [⟨0x404d4a, 0x404d4a, []⟩]
  regs := [.r9]

def rcx_40191a : Row where
  anchors := [Span.at 0x40190b]
  live := [⟨0x401913, 0x401913, []⟩]
  regs := [.rcx]

def r8_40191a : Row where
  anchors := [Span.at 0x4018f5]
  live := [⟨0x4018fb, 0x401913, []⟩]
  regs := [.r8]

def rcx_401efb : Row where
  anchors := [Span.at 0x401ee1]
  live := [⟨0x401ee9, 0x401ef4, []⟩]
  regs := [.rcx]

def r8_401efb : Row where
  anchors := [Span.at 0x401eee]
  live := [⟨0x401ef4, 0x401ef4, []⟩]
  regs := [.r8]

def rcx_402288 : Row where
  anchors := [Span.at 0x40226e]
  live := [⟨0x402276, 0x402281, []⟩]
  regs := [.rcx]

def r8_402288 : Row where
  anchors := [Span.at 0x40227b]
  live := [⟨0x402281, 0x402281, []⟩]
  regs := [.r8]

def r15_402647 : Row where
  anchors := [Span.at 0x40262a]
  live := [⟨0x402632, 0x40263d, []⟩]
  regs := [.r15]

def rcx_402647 : Row where
  anchors := [Span.at 0x40263d]
  live := [⟨0x402640, 0x402640, []⟩]
  regs := [.rcx]

def r8_402647 : Row where
  anchors := [Span.at 0x402637]
  live := [⟨0x40263d, 0x402640, []⟩]
  regs := [.r8]

def r14_4034ee : Row where
  anchors := [Span.at 0x4034d9]
  live := [⟨0x4034e1, 0x4034eb, []⟩]
  regs := [.r14]

def r9_403fac : Row where
  anchors := [Span.at 0x403f9a]
  live := [⟨0x403fa2, 0x403fa9, []⟩]
  regs := [.r9]

def r9_40413d : Row where
  anchors := [Span.at 0x40412b]
  live := [⟨0x404133, 0x40413a, []⟩]
  regs := [.r9]

def r14_4042d7 : Row where
  anchors := [Span.at 0x4042c1]
  live := [⟨0x4042c9, 0x4042d4, []⟩]
  regs := [.r14]

def r8_4035f6 : Row where
  anchors := [Span.at 0x4035e1]
  live := [⟨0x4035e6, 0x4035f0, []⟩]
  regs := [.r8]

def r8_40484b : Row where
  anchors := [Span.at 0x404836]
  live := [⟨0x40483b, 0x404845, []⟩]
  regs := [.r8]

def r8_404a15 : Row where
  anchors := [Span.at 0x404a00]
  live := [⟨0x404a05, 0x404a0f, []⟩]
  regs := [.r8]

def r14_4043d8 : Row where
  anchors := [Span.at 0x4043c0]
  live := [⟨0x4043c5, 0x4043d5, []⟩]
  regs := [.r14]

def r9_4043d8 : Row where
  anchors := [Span.at 0x4043cf]
  live := [⟨0x4043d5, 0x4043d5, []⟩]
  regs := [.r9]

def r8_404f19 : Row where
  anchors := [Span.at 0x404f01]
  live := [⟨0x404f09, 0x404f13, []⟩]
  regs := [.r8]

def r8_4051b9 : Row where
  anchors := [Span.at 0x4051a1]
  live := [⟨0x4051a9, 0x4051b3, []⟩]
  regs := [.r8]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r14_401256_closed : r14_401256.closed = true := by decide +kernel
theorem r8_401256_closed : r8_401256.closed = true := by decide +kernel
theorem r15_401256_closed : r15_401256.closed = true := by decide +kernel
theorem r14_401398_closed : r14_401398.closed = true := by decide +kernel
theorem r8_401398_closed : r8_401398.closed = true := by decide +kernel
theorem rcx_401398_closed : rcx_401398.closed = true := by decide +kernel
theorem r9_401398_closed : r9_401398.closed = true := by decide +kernel
theorem r8_401319_closed : r8_401319.closed = true := by decide +kernel
theorem r8_404d4c_closed : r8_404d4c.closed = true := by decide +kernel
theorem r9_404d4c_closed : r9_404d4c.closed = true := by decide +kernel
theorem rcx_40191a_closed : rcx_40191a.closed = true := by decide +kernel
theorem r8_40191a_closed : r8_40191a.closed = true := by decide +kernel
theorem rcx_401efb_closed : rcx_401efb.closed = true := by decide +kernel
theorem r8_401efb_closed : r8_401efb.closed = true := by decide +kernel
theorem rcx_402288_closed : rcx_402288.closed = true := by decide +kernel
theorem r8_402288_closed : r8_402288.closed = true := by decide +kernel
theorem r15_402647_closed : r15_402647.closed = true := by decide +kernel
theorem rcx_402647_closed : rcx_402647.closed = true := by decide +kernel
theorem r8_402647_closed : r8_402647.closed = true := by decide +kernel
theorem r14_4034ee_closed : r14_4034ee.closed = true := by decide +kernel
theorem r9_403fac_closed : r9_403fac.closed = true := by decide +kernel
theorem r9_40413d_closed : r9_40413d.closed = true := by decide +kernel
theorem r14_4042d7_closed : r14_4042d7.closed = true := by decide +kernel
theorem r8_4035f6_closed : r8_4035f6.closed = true := by decide +kernel
theorem r8_40484b_closed : r8_40484b.closed = true := by decide +kernel
theorem r8_404a15_closed : r8_404a15.closed = true := by decide +kernel
theorem r14_4043d8_closed : r14_4043d8.closed = true := by decide +kernel
theorem r9_4043d8_closed : r9_4043d8.closed = true := by decide +kernel
theorem r8_404f19_closed : r8_404f19.closed = true := by decide +kernel
theorem r8_4051b9_closed : r8_4051b9.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.KfSigkill.CryptoRows
