import ProvableZdr.Llama2c.BuildTokenizer.Data
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Slots
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerBudget
import ProvableZdr.Llama2c.Main.StartupLegs.MainSlot
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSlot
import ProvableZdr.Llama2c.ChatLoop.Slot
import ProvableZdr.Llama2c.BuildTokenizer.Machine.Slot
import ProvableZdr.Llama2c.Launch.StateSlot
import ProvableZdr.Llama2c.Main.Cleanup.Slots

namespace ProvableZdr.Llama2c.Composition.Concrete

open LinuxUser Mallocng

/-- Objects and the receipt census refer to the same reached chat prefix. -/
structure ChatPrefixSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop
    extends ProvableZdr.Llama2c.ChatLoop.ChatSlot l H s where
  receiptPages : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPagesAt l ds ProvableZdr.Llama2c.Main.BuildTokenizerSampler.afterSamplerPages

/-- Facts established by the owner of the incoming leg and consumed at the same cut.
    The prefix, heap and reached machine are the witnesses from `CutState`. -/
def CutExtra (c : Cut) (_launch : Launch) (_prefix : List Decision) (_heap : HeapState)
    (s : KernelState) : Prop :=
  match c with
  | .elf => _prefix = []
  | .main => MainSlot _launch _prefix _heap s
  | .parsed => ParsedSlot _launch _prefix _heap s
  | .checkpoint => ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSlot _launch _prefix _heap s
  | .weights => Word s (reg s .rsp + 48) 8 (reg s .rsp + 200).toNat ∧
      CheckpointConfigAt s (reg s .rsp + 200) ∧ WeightsSlot _launch _prefix _heap s
  | .weightsBack => Word s (reg s .rsp + 40) 8 (reg s .rsp + 192).toNat ∧
      CheckpointConfigAt s (reg s .rsp + 192) ∧ WeightsBackSlot _launch _prefix _heap s
  | .checkpointBack => CheckpointConfigAt s (reg s .rsp + 96) ∧ CheckpointBackSlot _launch _prefix _heap s
  | .state => StateSlot _launch _prefix _heap s
  | .transformerBack => ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TransformerBackSlot _launch _prefix _heap s
  | .tokenizer => ProvableZdr.Llama2c.BuildTokenizer.Machine.TokenizerSlot _launch _heap s ∧
      (∀ J ns k, Receipts _launch _prefix J ns k →
        J.dataPages ≤ (throughState.reverse.map Budget.need).sum)
  | .tokenizerBack => ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerBackSlot _launch _prefix _heap s
  | .sampler => ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerSlot _launch _heap s ∧
      ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPagesAt _launch _prefix ProvableZdr.Llama2c.Main.BuildTokenizerSampler.beforeSamplerPages
  | .samplerBack => ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerBackSlot _launch _prefix _heap s ∧
      ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPagesAt _launch _prefix ProvableZdr.Llama2c.Main.BuildTokenizerSampler.afterSamplerPages
  | .chat => ChatPrefixSlot _launch _prefix _heap s
  | .chatBack => ProvableZdr.Llama2c.Main.Cleanup.ChatBackSlot _launch _heap s
  | .freeSampler => ProvableZdr.Llama2c.Main.Cleanup.FreeSamplerSlot _launch _heap s
  | .samplerFreed => ProvableZdr.Llama2c.Main.Cleanup.SamplerFreedSlot _launch _heap s
  | .freeTokenizer => ProvableZdr.Llama2c.Main.Cleanup.FreeTokenizerSlot _launch _heap s
  | .tokenizerFreed => ProvableZdr.Llama2c.Main.Cleanup.TokenizerFreedSlot _launch _heap s
  | .freeTransformer => ProvableZdr.Llama2c.Main.Cleanup.FreeTransformerSlot _launch _heap s
  | .transformerFreed => ProvableZdr.Llama2c.Main.Cleanup.TransformerFreedSlot _launch _heap s
  | .mainBack => ProvableZdr.Llama2c.Main.Cleanup.MainBackSlot _launch _heap s
  -- CRT's CALL places the new RSP eight bytes below its value at mainBack.
  | .exit => ProvableZdr.Llama2c.Main.Cleanup.Resources _launch s (reg s .rsp - 968)

instance {l ds H s} : CoeOut (CutExtra .chat l ds H s) (ProvableZdr.Llama2c.ChatLoop.ChatSlot l H s) :=
  ⟨ChatPrefixSlot.toChatSlot⟩

end ProvableZdr.Llama2c.Composition.Concrete
