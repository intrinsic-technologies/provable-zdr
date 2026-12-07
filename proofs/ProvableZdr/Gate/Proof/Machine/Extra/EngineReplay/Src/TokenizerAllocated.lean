import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import LinuxUserProofs.Process.FileAllocation

/-! # The tokenizer's pages at a reached site

A stack growth hands out pages from the cursor of the backing store. A file read after a growth
holds the bytes it held before only if every page of the file lies below that cursor
(`InodeAllocated`). The child relation carries this for the model (`TrackedFile.jointAllocated`,
`.soloAllocated`). `TokenizerAllocatedAt` is the same fact for the tokenizer.

It is an input of `read` and `readv` of the tokenizer through a stack growth (`Src.GrowFile`,
`Src.ReachedCopy`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection

/-- The pages of the tokenizer lie below the allocation cursor on
both machines at every reached site. -/
def TokenizerAllocatedAt (run : ChildRun) (loaded : KernelState) : Prop :=
  ∀ {j s jt st e}, ChildSyscallSiteSrc run loaded j s jt st e →
    InodeAllocated j.external soloPorts.tokenizer ∧ InodeAllocated s.external soloPorts.tokenizer

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
