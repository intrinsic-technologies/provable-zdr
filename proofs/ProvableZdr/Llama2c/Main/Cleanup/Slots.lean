import ProvableZdr.Llama2c.Main.Cleanup.Resources
import ProvableZdr.Llama2c.Musl.Stdio.Physical
import ProvableZdr.Llama2c.BuildTokenizer.Records

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng
open Llama2c.Calls

/-- Allocation bases in the order used by the destructor in the linked image.
The tenth weight is the classifier at +128. The sixteen run-state fields begin at +136. -/
def transformerField (m : KernelData) (obj : BitVec 64) (i : Nat) : BitVec 64 :=
  let off := if i < 2 then 32+8*i else if i < 9 then 48+8*i else if i = 9 then 128 else 136+8*(i-10)
  memLoad m (obj+BitVec.ofNat 64 off) 64

structure Transformer (l : Launch) (H : HeapState) (s : KernelState) (base : BitVec 64) : Prop where
  object : reg s .rbx = base+80
  owns : ∀ i < 26, let p := transformerField s.external (base+80) i
    p = 0 ∨ ∃ n, (p,n) ∈ H.allocs
  distinct : ∀ i < 26, ∀ j < i, let p := transformerField s.external (base+80) i
    p ≠ 0 → p ≠ transformerField s.external (base+80) j
  classifier : transformerField s.external (base+80) 9 ≠ 0
  fd : memLoad s.external (base+80+264) 32 = 3
  descriptor : Musl.Stdio.DescriptorIs s.external 3 (.file l.ports.model)
  length : memLoad s.external (base+80+280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen
  mapping : MappedModel l H s.external (modelBase s.external base)

/-- The sorted array is read at teardown, after encode may have installed it. -/
structure Tokenizer (H : HeapState) (s : KernelState) (base : BitVec 64)
    (t : Llama2c.BuildTokenizer.Tables) (sorted : BitVec 64) : Prop where
  object : reg s .rbp = base+368
  vocab : memLoad s.external (base+368) 64 = t.vocab
  scores : memLoad s.external (base+376) 64 = t.scores
  index : memLoad s.external (base+384) 64 = sorted
  count : memLoad s.external (base+392) 32 = 32000
  records : Llama2c.BuildTokenizer.Records t H s.external 32000
  indexOwned : sorted = 0 ∨ (sorted,512000) ∈ H.allocs
  separate : ∀ i < 26, let p := transformerField s.external (base+80) i
    p ≠ 0 → p ≠ t.vocab ∧ p ≠ t.scores ∧ p ≠ sorted ∧ ∀ j < 32000, p ≠ t.ptr s.external j

def WithTokenizer (l : Launch) (H : HeapState) (s : KernelState)
    (base : BitVec 64) : Prop :=
  Resources l s base ∧ Transformer l H s base ∧ ∃ t sorted, Tokenizer H s base t sorted

def BeforeSampler (l : Launch) (H : HeapState) (s : KernelState)
    (base : BitVec 64) : Prop :=
  WithTokenizer l H s base ∧
    let p := memLoad s.external (base+56) 64
    (p = 0 ∨ (p,256000) ∈ H.allocs) ∧
    (p ≠ 0 → (∀ i < 26, p ≠ transformerField s.external (base+80) i) ∧
      p ≠ memLoad s.external (base+368) 64)

def ChatBackSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  BeforeSampler l H s (reg s .rsp)

def FreeSamplerSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  BeforeSampler l H s (reg s .rsp+8)

def SamplerFreedSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  WithTokenizer l H s (reg s .rsp)

/-- B4's free_tokenizer entry sees the caller's objects eight bytes above its RSP. -/
def FreeTokenizerSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  WithTokenizer l H s (reg s .rsp+8) ∧ Word s (reg s .rsp) 8 Cut.tokenizerFreed.pc.toNat

def BeforeTransformer (l : Launch) (H : HeapState) (s : KernelState)
    (base : BitVec 64) : Prop := Resources l s base ∧ Transformer l H s base

def TokenizerFreedSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  BeforeTransformer l H s (reg s .rsp)

def FreeTransformerSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  BeforeTransformer l H s (reg s .rsp+8)

/-- The classifier made the allocator warm before the first destructor.
Every native free preserves that fact through its cold-return implication. -/
def TransformerFreedSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  Resources l s (reg s .rsp) ∧ H.ctx.initDone ≠ 0

def MainBackSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop :=
  Resources l s (reg s .rsp-976) ∧ H.ctx.initDone ≠ 0

end ProvableZdr.Llama2c.Main.Cleanup
