import ProvableZdr.Llama2c.Musl.Fn.ExitFootprint
import ProvableZdr.Llama2c.Musl.Fn.FiniArray.Launch
import ProvableZdr.Llama2c.Musl.Stdio.StackInv

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Musl.Stdio

/-- Slot zero is the return PC pushed by exit before each hook. -/
abbrev siteSlot (c : ExitCall) (i : Nat) := c.rsp-BitVec.ofNat 64 (16+8*i)

/-- Extra entry facts used by the shutdown code, all at the incoming
    memory. The FILE windows, permissions and unlocked lock are in exitSpec. -/
structure Geometry (files : List OpenFileSlot) (c : ExitCall) : Prop where
  stackSlots : ∀ i j : Fin 7, i≠j → Apart c.mem (siteSlot c i) 8 (siteSlot c j) 8
  globals : Crt.FiniArray.Globals c.mem
  tableApart : ∀ w∈writes c, Apart c.mem Crt.FiniArray.first 8 w.1 w.2
  weakApart : ∀ w∈writes c, Apart c.mem Crt.Dtor.weakSlot 8 w.1 w.2
  flagApart : Apart c.mem Crt.Dtor.completed 1 (c.rsp-64) 64
  ioApart : StackApart c.mem files [(lockAddr,4),(Crt.Dtor.completed,1)]
  process : ∀ tid, CallsTaskEntry c.mem tid → LinuxUserProofs.VM.ExitReady c.mem tid

end ProvableZdr.Llama2c.Exit.History
