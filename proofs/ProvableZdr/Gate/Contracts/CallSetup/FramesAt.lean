import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs

/-- The top slot and return address at the selected gate RETs strictly before this endpoint. -/
abbrev FramesAt := Census.FramesAt

theorem FramesAt.prefix {h rest : List Edge} (frames : FramesAt (h ++ rest)) : FramesAt h := by
  rintro pre e tail rfl
  exact frames (tail := tail ++ rest) (by simp)

theorem FramesAt.of_own (live : Coverage.Pid1LiveFramesOwn) (ret : Receive.Pid1RetAlignedOwn)
    {h s w} (inv : Invariant installed h s w) : FramesAt h := by
  rintro pre e tail split active ⟨lo,hi,opcode⟩
  obtain ⟨v,before⟩ := inv.prefix pre.length e (by simp [split])
  have prior : Invariant installed pre e.before v := by rw [split] at before; simpa using before
  obtain ⟨f,older,stack,top⟩ := ret prior active lo hi opcode
  exact ⟨f,older,stack,top,live prior f (stack ▸ List.mem_cons_self)⟩

end ProvableZdr.Gate.Proof.CallSetup
