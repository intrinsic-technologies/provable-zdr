import ProvableZdr.Llama2c.Calls.SlotLayout
import ProvableZdr.Llama2c.Musl.Stdio.FreadArgs

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- All five header destinations lie on the caller's stack above the fread
return address. The property also covers the 28 config bytes in the outer
transformer object. -/
structure HeaderRoom (c : Call) (above : Nat) : Prop where
  window : Window c.mem c.rsp 2208 above
  top : 8 ≤ above
  rep : FileRep c.mem (Fread.fp c) .checkpoint
  allocated : Readable c.mem (Fread.fp c) allocationBytes
  offStack : NumDisjoint (Fread.fp c,allocationBytes) (windowRange c.rsp 2208 above)
  destLow : c.rsp.toNat+8 ≤ (Fread.dst c).toNat
  destHigh : (Fread.dst c).toNat+(Fread.size c).toNat ≤ c.rsp.toNat+above
  destWrite : Writable code c.mem (Fread.dst c) (Fread.size c).toNat

end ProvableZdr.Llama2c.ReadCheckpoint
