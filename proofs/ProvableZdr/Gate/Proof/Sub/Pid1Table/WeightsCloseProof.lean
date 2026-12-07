import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsReload
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsModelLedger
import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census
open Sub.Kept Sub.Pid1FdSources Sub.Pid1FdSources.ModelOpen Sub.Pid1OpenSites Pid1Entries.State

theorem library_state_two : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc) := by
  intro pc mem h s w i u es inv src on ip step old
  have small : pc < 2^64 := (show ∀ p ∈ libraryRepeatStores, p < 2^64 from by decide +kernel) pc mem
  have pos : s.RIP.toNat = pc := by rw [ip]; exact Nat.mod_eq_of_lt small
  exact LibStores.rep_keepsS pc mem inv src on pos step stateAddr
    (by unfold LibStores.RepClear stateAddr; decide : LibStores.RepClear stateAddr) ▸ old

end ProvableZdr.Gate.Proof.Sub.Pid1Table
