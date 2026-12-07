import ProvableZdr.Gate.Proof.Sub.Pid1Sites.InitialRecord
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateTable
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.BootByte

/-! # `InitialRecordAt`

`InitialRecordAt` (`Machine/Cut/RestSources.lean`) from its three suppliers:
* the site: `bootSiteAtRecord` (`InitialRecord.lean`);
* `phase` and `session`: the boot ledger. `bootLedger_of_inv` carries it to every
  reachable state with `Boot.bootLedger_init` and `Boot.bootLedger_step` (existing
  claims); `BootState` has both fields;
* `tag`: `State.bootTag_of`, from `StateStep` (`stateStep_of_spill_all`), whose one
  premise is `OutputSpill`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Sites
open Spec Spec.Gate LinuxUser

/-- The boot ledger at every reachable state (from `Boot.bootLedger_init`,
`Boot.bootLedger_step`). -/
theorem bootLedger_of_inv {h s w} (inv : Invariant installed h s w) : Boot.BootLedger h s := by
  have key : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → Boot.BootLedger h s := by
    intro n
    induction n with
    | zero =>
      intro h s w len inv
      cases hreach : inv.reached with
      | boot ok loaded => exact Boot.bootLedger_init ok loaded
      | snoc => simp at len
    | succ n ih =>
      intro h s w len inv
      cases hreach : inv.reached with
      | boot ok loaded => exact Boot.bootLedger_init ok loaded
      | @snoc hist src d _ es _ step =>
        have short : hist.length ≤ n := by simp at len; omega
        obtain ⟨v, arch⟩ := inv.prefix hist.length ⟨src, d, s, es⟩ (by simp)
        have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
        exact Boot.bootLedger_step prior (Sub.Kept.parts_of_inv prior) (Sub.Kept.past_of_inv prior)
          prior.sourceFacts.extra.transfers (ih short prior) inv.sourceFacts.machine step
  exact key h.length (Nat.le_refl _) inv

end ProvableZdr.Gate.Proof.Sub.Pid1Sites
