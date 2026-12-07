import ProvableZdr.Llama2c.Launch.HeapCarry
import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory
import LinuxUserProofs.VM.Context

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng
open Llama2c.Calls

/-- Caller bytes retained by each inner free, including the exit-time FILE and TLS cells. -/
def staticKeep : List Range :=
  Musl.Stdio.FileHeap.staticRanges ++
    [(0x416fa8,8),(0x416fe0,8),(0x417328,4),(0x417320,1),(0x418078,8),(0x4180a8,4)]

def mainKeep (base : BitVec 64) : List Range := (base,976) :: staticKeep

abbrev mappingLength : Nat := 7160352768

def modelBase (m : KernelData) (base : BitVec 64) : BitVec 64 := memLoad m (base+80+272) 64

def MappedModel (l : Launch) (H : HeapState) (m : KernelData) (p : BitVec 64) : Prop :=
  p.toNat % 4096 = 0 ∧ p.toNat + mappingLength ≤ Memory.userLimit ∧
    (∀ r ∈ (heapEnv l).foreign, NumDisjoint (p,mappingLength) r) ∧
    (∀ r ∈ H.regions, NumDisjoint (p,mappingLength) r.range) ∧ Readable m p mappingLength

/-- The model mapping survives the sampler free and the tokenizer's frees. -/
def freeKeep (m : KernelData) (base : BitVec 64) : List Range :=
  (modelBase m base,mappingLength) :: mainKeep base

/-- Main's caller frame on the actual post-chat stack. -/
structure Resources (l : Launch) (s : KernelState) (base : BitVec 64) : Prop where
  fs : word (argsOf (Machine.ThreadContext.capture s)) 53 = 0x418078
  errno : ErrnoOk (heapEnv l) s.external 0x418078
  df : (argsOf (Machine.ThreadContext.capture s))[22].get 1 = 0
  aligned : base.toNat % 16 = 0
  window : Window s.external (base+968) 32712 56
  foreignStack : Musl.Stdio.FileHeap.Foreign (heapEnv l) (base+968-32712) (32712+56)
  stackBase : 0x419000 ≤ (base+968).toNat-32712

end ProvableZdr.Llama2c.Main.Cleanup
