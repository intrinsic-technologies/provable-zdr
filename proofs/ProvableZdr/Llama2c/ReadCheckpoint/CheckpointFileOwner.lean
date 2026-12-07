import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointAfterMalloc
import ProvableZdr.Mallocng.ScratchDepth.FreePost

/-! # The checkpoint FILE's mapped owner

`FileMalloc.answer` keeps only `NewAlloc` for the FILE. The first FILE malloc's
return (`checkpointFdopenFirstRet`, `checkpointMallocReceiptAtRet`) also proves
that the FILE is a slot of a mapped group: every heap call on the returned heap
`J` has `Free.MappedAllocation` for it. `FileOwner` keeps that witness beside
`FileMalloc` (an additive record, so `FileMalloc`, `ReaderFrame` and
`ReaderFiles` stay unchanged). The `fclose` at `b16` uses it to run its nested
`free` under the tight mapped free contract (`ScratchDepth.file_free_sentinels`). -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader

open X86 X86Proofs LinuxUser LinuxUserProofs Composition Mallocng

/-- The FILE returned by the first malloc is a mapped slot of the heap `p.J`. -/
def FileOwner {l : Launch} (p : FileMalloc l) : Prop :=
  ∀ d : HeapCall, d.H = p.J → Free.MappedAllocation d (word p.mid.values 0)

/-- Populate `FileOwner` from the non-null arm of the first FILE malloc's return,
    in the shape `checkpointFdopenFirstRet` and `checkpointMallocReceiptAtRet`
    give it (with `p.J` and `p.mid` the returned heap and output). -/
theorem FileOwner.ofReturn {l : Launch} {p : FileMalloc l} {fresh : Prop}
    (result : word p.mid.values 0 = 0 ∨
      (fresh ∧ ∀ d : HeapCall, d.H = p.J → Free.MappedAllocation d (word p.mid.values 0)))
    (nonNull : word p.mid.values 0 ≠ 0) : FileOwner p :=
  (result.resolve_left nonNull).2

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
