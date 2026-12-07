import ProvableZdr.Llama2c.Main.Cleanup.Slots
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerBudget
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptGap
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Vocabulary
import ProvableZdr.Llama2c.Launch.ParsedSlot
import ProvableZdr.Llama2c.Launch.TransformerCompute

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- The checkpoint has been closed and unmapped tokenizer pages and the
parsed pathname are ready for B4. Its EDX and return word come from the CALL. -/
structure TransformerBackSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop
    extends MainLocals l H s (reg s .rsp) where
  built : Cleanup.Transformer l H s (reg s .rsp)
  prior : heapCallsClosed l ds
  frontBound : ∀ J ns k, Receipts l ds J ns k →
    J.dataPages ≤ (throughState.reverse.map Budget.need).sum
  path : ParsedPath H s.external (reg s .rsp) (memLoad s.external (reg s .rsp+16) 64) 116
  modelFd : DescriptorIs s.external 3 (.file l.ports.model)
  freeFd : ∃ t, s.external.currentFileTable? = some t ∧ t.descriptors.get? 4 = none ∧
    ∀ fd, 4 < fd → t.descriptors.get? fd = none
  unmapped : ∀ x mp pg, (LinuxUserProofs.Memory.space s.external).mappingAt? x = some mp →
    mp.kind.filePage? = some pg → pg.file ≠ l.ports.tokenizer
  zero : (LinuxUserProofs.Memory.space s.external).mappingAt? 0 = none
  control : MxcsrDefault s
  compute : TransformerCompute H s.external (reg s .rsp)

/-- B4's actual tokenizer and its 32,000 live strings in the heap at this cut.
The callee-saved RBP is the address passed to chat. -/
structure Tokenized (l : Launch) (H : HeapState) (s : KernelState) (base : BitVec 64) : Prop
    extends MainLocals l H s base where
  tokenizer : reg s .rbp = base+368
  built : Cleanup.Transformer l H s base
  words : ∃ tables, Cleanup.Tokenizer H s base tables 0 ∧
    ChatLoop.Activation.Vocabulary s.external H (base+368) tables
  zero : (LinuxUserProofs.Memory.space s.external).mappingAt? 0 = none
  control : MxcsrDefault s
  compute : TransformerCompute H s.external base

/-- Every receipt classification at this prefix respects the tokenizer page
budget, including both classifications of the 57-byte allocations. -/
structure TokenizerBackSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop where
  objects : Tokenized l H s (reg s .rsp)
  closed : heapCallsClosed l ds
  dataPagesBound : ∀ J fixed k, Receipts l ds J fixed k → J.dataPages ≤ beforeSamplerPages

/-- The three stores made by the inlined build_sampler, before the allocator
returns the array pointer in RAX and main stores it at base+56. -/
structure SamplerFields (m : KernelData) (base : BitVec 64) : Prop where
  vocab : memLoad m (base+48) 32 = 32000
  options : memLoad m (base+64) 64 = 0x3f66666600000000
  seed : memLoad m (base+72) 64 = 1

def SamplerSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  let base := reg s .rsp+8
  Tokenized l H s base ∧ SamplerFields s.external base

def SamplerBackSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop :=
  let base := reg s .rsp
  Tokenized l H s base ∧ SamplerFields s.external base ∧ heapCallsClosed l ds ∧
    (reg s .rax = 0 ∨ (reg s .rax,256000) ∈ H.allocs) ∧
  (reg s .rax ≠ 0 →
    (∀ i<26, reg s .rax ≠ Cleanup.transformerField s.external (base+80) i) ∧
    reg s .rax ≠ memLoad s.external (base+368) 64)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
