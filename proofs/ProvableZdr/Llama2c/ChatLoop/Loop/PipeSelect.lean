import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.ChatLoop.Loop.Select

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs

/-- Select the forced token after either a first or repeated pipe prompt. -/
theorem PipeMemoryAt.select {l c m H phase epoch user again pos v}
    (mem : PipeMemoryAt l c m H phase epoch user) (count : CountEntry c again pos v m)
    (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 7 (Assistant.count again v m st)
      ((ForwardSite.block (Assistant.computeSite again) w m).withStack st) ∧
      Selected c (Assistant.computeSite again) pos true w m :=
  selectFreshFromStorage mem.toStorage count st

/-- Continue without a new prompt using the token array at this pipe visit. -/
theorem PipeState.select {l c pos v m} (state : PipeState l c pos v m)
    (position : (word v 5).setWidth 32 = BitVec.ofNat 32 pos) (bound : pos < 512)
    (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 6 (Assistant.choose v m st)
      ((ForwardSite.block .subsequent w m).withStack st) ∧ Selected c .subsequent pos false w m := by
  obtain ⟨_,_,_,_,mem⟩ := state.memory
  exact selectNextFromStorage state mem.toStorage position bound st

end ProvableZdr.Llama2c.ChatLoop.Loop
