import ProvableZdr.Llama2c.Musl.Fmt.Print.Count

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs

structure OutputRegs (v w : Regs) (B next : BitVec 64) (n : Nat) (ptr : BitVec 64) (len sign : Nat) : Prop where
  sp : word w 4=B
  bp : word w 5=B+320#64
  cursor : word w 3=next
  count : word w 8=u64 n
  prefixLen : word w 9=u64 sign
  payloadLen : word w 10=u64 len
  width : word w 11=0
  flags : word w 13=0
  payload : word w 14=ptr
  df : w[22]=v[22]
  ctrl : savedControls w=savedControls v

end ProvableZdr.Llama2c.Musl.Fmt.Print
