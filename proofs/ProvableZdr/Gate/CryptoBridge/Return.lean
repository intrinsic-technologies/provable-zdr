import LinuxUserProofs.Bridge.Ascon

/-! Transport the final near RET of a crypto call. The boundary is the caller's, so
the same rule also applies when the wrapper returns by tail-calling another routine. -/

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Platform LinuxUserProofs.Bridge

/-- The concrete postcondition at the first caller boundary. The selected user reference
also identifies the address space whose watched bytes are equal to the RAM result. -/
structure Done (tid : Tid) (b : ReturnBoundary) (watch : BitVec 64 → Prop)
    (r : RamState) (k : KernelState) : Prop extends Ascon.Returned tid watch r k where
  user : ∃ t : KernelData.UserExecution k.external tid, k.external.userExecution? tid = some t
  pc : k.RIP = b.rip
  sp : k.regValue .rsp = b.rsp

end ProvableZdr.Gate.CryptoBridge
