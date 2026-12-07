import ProvableZdr.Gate.CryptoBridge.FootprintInterval
import ProvableZdr.Gate.CryptoBridge.AesGcm.Guards
import ProvableZdr.Gate.CryptoBridge.Projected

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

inductive CutOp where
  | rotate | complement | xorLoad (dst : BitVec 5) | xorStore | highStore (src : BitVec 3)

def MemoryCut.op (c : MemoryCut) : CutOp :=
  match c.encoding with
  | .rotate _ => .rotate
  | .notPlain _ | .notIndexed _ => .complement
  | .xorLow r _ => .xorLoad (gprNumber 0 0 r)
  | .xorHigh r _ => .xorLoad (gprNumber 0 1 r)
  | .xorStore _ => .xorStore
  | .byteStore src _ => .highStore src

def CutOp.eval {σ : Type} [PhysicalMemory σ] (op : CutOp) (p : BitVec 64) (n : Nat)
    (am : AddrMode) (s : X86.State σ) : Effect :=
  match op with
  | .rotate => rolMEffect p n 16 am 8 s
  | .complement => notMEffect p n 16 am s
  | .xorLoad reg => xorR16M16Effect p n reg am s
  | .xorStore => xorMREffect p n 16 0 am s
  | .highStore reg => movM8R8NoRexEffect p n reg am s

/-- The normalization picks the same register numbers, operand modes and rotate
count as the instruction theorem for every frozen cut. -/
theorem MemoryCut.evaluated {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (c : MemoryCut) (p : BitVec 64) (s : X86.State σ) :
    (c.ruleAt p).effect s = c.op.eval p (c.ruleAt (σ := σ) p).bytes.length c.mode s := by
  cases c <;> rfl

end ProvableZdr.Gate.CryptoBridge.AesGcm
