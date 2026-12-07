import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Serving
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.DecryptTight

/-! # `LaunchServing` without premises

The decrypt-failure wipe stores below the counter
(`Sub.Kept.PhaseLoops.DecryptTight.decrypt_within`, bound `0x5510d0`), which is
`WipeBelowCounter`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Serving
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup

theorem wipeBelowCounter_holds : WipeBelowCounter := by
  intro pc mem h s w i u es inv sel ip step
  have m : pc ∈ Sub.Kept.PhaseLoops.DecryptTight.storePCs := mem
  exact Sub.Kept.PhaseLoops.DecryptTight.decrypt_within pc m inv sel ip step

/-- **`LaunchServing`**: the serving facts at the launch call's argument setup `0x400ec8`. -/
theorem launchServing_holds :
    ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x400ec8 →
      ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
        bytesAt s 0x5510d0 (littleBytes 8 w.next) :=
  launchServing_of_wipe wipeBelowCounter_holds

end ProvableZdr.Gate.Proof.Pid1Entries.Serving
