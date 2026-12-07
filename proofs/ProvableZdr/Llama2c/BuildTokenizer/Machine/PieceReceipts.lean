import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceRoom

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open LinuxUser Composition Composition.Concrete Mallocng ProvableZdr.Llama2c.Main.BuildTokenizerSampler

/-- The receipt census carried by a piece-loop head. It is universal in the
heap witness, so later native continuations can choose their actual receipt
classification without changing the invariant. -/
abbrev PieceReceipts (l : Launch) (ds : List Decision) : Prop :=
  ∀ J fixed encodes, Receipts l ds J fixed encodes →
    J.dataPages ≤ beforeSamplerPages

theorem PieceReceipts.pages {l ds J ns k}
    (prior : PieceReceipts l ds) (history : Receipts l ds J ns k) :
    J.dataPages ≤ beforeSamplerPages :=
  prior J ns k history

end ProvableZdr.Llama2c.BuildTokenizer.Machine
