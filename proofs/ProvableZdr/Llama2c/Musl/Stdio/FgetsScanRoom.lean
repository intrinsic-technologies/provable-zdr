import ProvableZdr.Llama2c.Musl.Stdio.FgetsEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev first := FileKind.buffer stdin .stdin + 1

abbrev scratch (c : Call) := c.rsp - 80
abbrev scanPC : Ptr := 0x40872e
def scanWrites (c : Call) : List Range := [(scratch c,8),(scratch c-8,8)]

structure ScanRoom (c : Call) (m : KernelData) (n : Nat) (start : Ptr := first) : Prop where
  pos : Readable m (stdin+8) 8
  last : Readable m (stdin+16) 8
  read : Readable m (scratch c) 8
  write : Writable code m (scratch c) 8
  readBelow : Readable m (scratch c-8) 8
  writeBelow : Writable code m (scratch c-8) 8
  distinct : Apart m (scratch c) 8 (scratch c-8) 8
  source : ∀ i < n, Apart m (start+BitVec.ofNat 64 i) 1 (scratch c) 8 ∧
    Apart m (start+BitVec.ofNat 64 i) 1 (scratch c-8) 8

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
