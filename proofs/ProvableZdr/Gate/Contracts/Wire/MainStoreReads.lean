import ProvableZdr.Gate.Contracts.Wire.MainStoresData

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- Each source denotes an actual lifted store into writable gate BSS. The
word misses the saved scalar and every read-only segment. The pre-pause
premise concerns the terminal region, which contains the store itself. -/
theorem MainRipStore.readback (row : MainRipStore) {h s w u} (i : StepInputs)
    (inv : Invariant installed h s w) (active : gateUser s) (pc : s.RIP = row.pc)
    (frame : u.external = (applyWrites s (writesAt s.RIP (attemptState s i.bits) row.location.body)).external)
    (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) :
    StoreReads h s u := by
  obtain ⟨value,word⟩ := row.word s (attemptState s i.bits)
  rw [pc,word] at frame
  exact StoreReads.of_gateBss_word inv active row.address value frame
    (by cases row <;> decide) (by cases row <;> decide) (by cases row <;> decide) beforePause

end ProvableZdr.Gate.Proof.GateCase
