import ProvableZdr.Llama2c.BuildTokenizer.EncodeScan
import ProvableZdr.Llama2c.BuildTokenizer.EncodeReplace

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Img.Fn.encode

structure MergeState (g : InputLayout) (ids : List Nat) (v : Regs) (m : KernelData) : Prop where
  regs : g.RegsAt v
  frame : KeptBytes g.seed m g.mergeWrites
  stored : Stored m g.array g.num ids
  valid : Sequence ids
  cap : ids.length≤1152

def passLimit := 44500000

end ProvableZdr.Llama2c.BuildTokenizer.Encode
