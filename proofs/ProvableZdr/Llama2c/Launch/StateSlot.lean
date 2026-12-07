import ProvableZdr.Llama2c.Launch.HeapCarry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals
import ProvableZdr.Llama2c.Launch.WeightPrefix
import ProvableZdr.Llama2c.Launch.ParsedSlot
import ProvableZdr.Llama2c.Launch.TransformerCompute

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86Proofs LinuxUser LinuxUserProofs Llama2c Mallocng Musl.Stdio ProvableZdr.Llama2c.Main.BuildTokenizerSampler

/-- The seven parsed 32-bit config words at the transformer's physical base. -/
def CheckpointConfigAt (s : KernelState) (addr : BitVec 64) : Prop :=
  Readable s.external addr 28 ∧
  ∀ off value, (off, value) ∈ ([(0,4096), (4,11008), (8,32), (12,32),
    (16,32), (20,32000), (24,4096)] : List (Nat × Nat)) →
    memLoad s.external (addr + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 value

/-- The tokenizer pathname and descriptor state after reopening the checkpoint. -/
structure CheckpointFiles (l : Launch) (H : HeapState) (s : KernelState) (base : BitVec 64) : Prop where
  path : ParsedPath H s.external base (memLoad s.external (base+16) 64) 116
  modelFd : DescriptorIs s.external 3 (.file l.ports.model)
  freeFd : ∃ t, s.external.currentFileTable? = some t ∧ t.descriptors.get? 4 = none ∧
    ∀ fd, 4 < fd → t.descriptors.get? fd = none
  unmapped : ∀ x mp pg, (LinuxUserProofs.Memory.space s.external).mappingAt? x = some mp →
    mp.kind.filePage? = some pg → pg.file ≠ l.ports.tokenizer
  zero : (LinuxUserProofs.Memory.space s.external).mappingAt? 0 = none

set_option maxRecDepth 8192 in
structure WeightsSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop
    extends MainLocalsMem l H s (reg s .rsp + 120), CheckpointFiles l H s (reg s .rsp + 120) where
  receiptBound : ∀ J ns k, Receipts l ds J ns k → J.dataPages ≤ Budget.need 1264
  steps : Word s (reg s .rsp + 64) 8 512
  seed : Word s (reg s .rsp + 72) 8 1
  options : Word s (reg s .rsp + 80) 8 0x3f66666600000000
  classifier : reg s .rcx = 0
  mapping : Readable s.external (memLoad s.external ((reg s .rsp + 200) + 272) 64) Spec.Llama2c.ckptLen
  fdWord : memLoad s.external ((reg s .rsp + 200) + 264) 32 = 3
  lengthWord : memLoad s.external ((reg s .rsp + 200) + 280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen
  provenance : let p := memLoad s.external ((reg s .rsp + 200) + 272) 64
    p.toNat % 4096 = 0 ∧ p.toNat + 7160352768 ≤ Memory.userLimit ∧
    (∀ r ∈ (heapEnv l).foreign, NumDisjoint (p, 7160352768) r) ∧
    (∀ r ∈ H.regions, NumDisjoint (p, 7160352768) r.range) ∧
    Readable s.external p 7160352768
  gs : Readable s.external 0x417324 4 ∧ memLoad s.external 0x417324 32 = 64
  control : Prelude.Execution.CallingConvention.mxcsrControlBits ((LinuxUserProofs.VM.argsOf (Machine.ThreadContext.capture s))[39].get 32) =
    Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80

/-- The physical FILE allocation and the mapper's ten requests bound every
    receipt history at this prefix, including histories with another ghost heap. -/
def CheckpointPageBound (l : Launch) (ds : List Decision) : Prop :=
  ∀ J ns k, Receipts l ds J ns k → J.dataPages ≤ (([1264] ++ Concrete.weights).map Budget.need).sum

/-- The reader has returned from the mapper. Its own stack still holds main's
    registers until the epilogue pops them into the builder continuation. -/
structure WeightsBackSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop
    extends MainLocalsMem l H s (reg s .rsp + 112), CheckpointFiles l H s (reg s .rsp + 112) where
  steps : Word s (reg s .rsp + 56) 8 512
  seed : Word s (reg s .rsp + 64) 8 1
  options : Word s (reg s .rsp + 72) 8 0x3f66666600000000
  weights : WeightPrefix l H s (reg s .rsp + 112)
  receiptBound : CheckpointPageBound l ds
  control : MxcsrDefault s
  compute : WeightsCompute H s.external (reg s .rsp + 112)

/-- After the reader's RET, main's callee-saved registers are live again. -/
structure CheckpointBackSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop
    extends MainLocals l H s (reg s .rsp + 16), CheckpointFiles l H s (reg s .rsp + 16) where
  weights : WeightPrefix l H s (reg s .rsp + 16)
  receiptBound : CheckpointPageBound l ds
  control : MxcsrDefault s
  compute : WeightsCompute H s.external (reg s .rsp + 16)

/-- Main's frame while the state allocator is entered through the transformer's
    tail call. Its return address occupies the eight bytes immediately below main's base. -/
structure StateSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop
    extends MainLocals l H s (reg s .rsp + 8), CheckpointFiles l H s (reg s .rsp + 8) where
  config : CheckpointConfigAt s (reg s .rsp + 88)
  weights : WeightPrefix l H s (reg s .rsp + 8)
  receiptBound : CheckpointPageBound l ds
  control : MxcsrDefault s
  compute : WeightsCompute H s.external (reg s .rsp + 8)

end ProvableZdr.Llama2c.Composition.Concrete
