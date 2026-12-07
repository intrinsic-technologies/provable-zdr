import ProvableZdr.Gate.TraceProofs.RegularReadEffect
import ProvableZdr.Gate.TraceProofs.WritableReadPrefix

/-! Pair an accepted scalar regular-file read packet from dispatch through the kernel update. -/

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- A transfer leaves the caller, pipes and KVM objects as they were. The regular
open-file update preserves the absence of KVM descriptors. -/
theorem ReadChoiceView.after_facts {k table} (file : Read.FileTarget.Context k table) (backing : BackingStore)
    (choice : ReadChoiceView) (before : NoKvm k) :
    let u := choice.after file backing
    u.current = k.current ∧ u.tasks = k.tasks ∧ u.pipes = k.pipes ∧ NoKvm u := by
  have target : ∀ o, file.openFile.target ≠ .driver (.kvm o) := by
    intro o; rw [file.targetIsFile]; exact nofun
  have base : NoKvm {k with backing} := ⟨before.files,before.vms⟩
  have moved (n : Nat) := noKvm_setOpenFileOffset base file.entry.openFileId file.openFile n target
  cases choice with
  | failed => exact ⟨rfl,rfl,rfl,before⟩
  | transferred => exact ⟨rfl,rfl,rfl,moved _⟩
  | stopped n =>
    by_cases zero : n = 0 <;> simp only [ReadChoiceView.after,zero,↓reduceIte]
    · exact ⟨trivial,trivial,trivial,base⟩
    · exact ⟨rfl,rfl,rfl,moved _⟩

end LinuxUserProofs.EngineProjection
