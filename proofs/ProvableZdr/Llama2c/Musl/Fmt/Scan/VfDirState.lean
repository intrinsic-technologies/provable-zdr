import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfTable

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-- The three local variables used after the scanner reads the directive. -/
structure VfLocals (c : VfCall) (B : BitVec 64) (m : KernelData) : Prop where
  dst : memLoad m (B + 224#64) 64 = c.dst
  conv : memLoad m (B + 236#64) 32 = 88#32
  size : memLoad m (B + 244#64) 32 = 4294967294#32

/-- Entry to the width-limited scan at block 103. -/
structure VfWidth (c : VfCall) (B p : BitVec 64) (d : BitVec 8) (s : SF) (v : Regs) (m : KernelData) : Prop where
  r3 : Value.get 64 v[3] = c.ap
  r4 : Value.get 64 v[4] = B + 224#64
  r5 : Value.get 64 v[5] = 0#64
  r12 : Value.get 64 v[12] = 2#64
  r14 : Value.get 64 v[14] = 4272255#64
  r15 : Value.get 64 v[15] = p
  df : v[22] = c.args[22]
  ctl : savedControls v = savedControls c.args
  fr : VfFrame c B p 24#32 d m
  live : Live m p c.src s
  st : s.At c.src 3 6
  locals : VfLocals c B m

end ProvableZdr.Llama2c.Musl.Fmt.Scan
