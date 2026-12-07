import LinuxUserProofs.Process.RegularReadvTransfer
import ProvableZdr.Gate.TraceProofs.VectorReadDescriptor
import ProvableZdr.Gate.LinuxLemmas.Read

/-! Dispatch regular-file readv on the selected descriptor after the actual iovec import. -/
namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

private theorem selected_regular {k c} (regular : ReadIovecRegularContext k c) :
    readIovecRegularContext? k c = some regular := by
  rcases regular with ⟨size,pages,kind,contents,bound,rfl⟩
  unfold readIovecRegularContext?
  split
  · split
    · rename_i _ _ found
      obtain ⟨rfl,rfl⟩ := FileContents.known.inj (Option.some.inj (contents.symm.trans found))
      rfl
    all_goals rename_i found; rw [contents] at found; cases found
  all_goals rename_i neq; rw [kind] at neq; cases neq

end LinuxUserProofs.EngineProjection
