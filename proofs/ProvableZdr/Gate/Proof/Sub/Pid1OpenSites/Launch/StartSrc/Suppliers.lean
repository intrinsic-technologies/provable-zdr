import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc.Base
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.ReqArm
import ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntryCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.LoadEntry

/-! # O1 and K on `InvSrc` (for `launchStartingAt`)

Two premises of the REQ/END walk (`StartSrc/Base.lean`) at states with source facts, without the
history induction:
* `windowSite_src : WindowSiteSrc` (O1): `ReqArm.rinv_of_parts` with the parts of the source facts.
  Its kind premise at each earlier state is `Receive.r12_at_request_solo_on`, from the prior
  transfers of that state's source facts, so no `GateTransferCoverage` is needed. Then as
  `requestWindowSite_of` (`ReqArm.lean`).
* `reqEntry_src : ReqEntrySrc` (K): the read-section walk from the source facts
  (`Pid1Entries.walk_src`), its clause at the REQ/END entry 0x400e89, and
  `ReqEntry.reqEntryArrival_at`, as `reqEntryArrival_of` (`MTruncate/ReqEntryArrival.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc
open Spec Spec.Gate LinuxUser CallSetup

/-- **O1** on `InvSrc`: at the `je` `0x400eaf` the site is `.request` or `.finish`. -/
theorem windowSite_src : WindowSiteSrc := by
  intro h s w g sel pc
  have arm : ReqArm.RInv h s :=
    ReqArm.rinv_of_parts g.toInvariant (Sub.Kept.parts_of_src g.src) (Sub.Kept.past_of_src g.src)
      (fun {pre x tail} split => by
        obtain ⟨_, inv'⟩ := Receive.inv_step_source g.toInvariant split
        exact fun active atPC noChild =>
          Receive.r12_at_request_solo_on (Sub.Kept.src_prefix g.src split).extra.transfers inv'
            active atPC noChild)
  exact arm.arm _ (ReqArm.here_capture sel) (by rw [ReqArm.capture_rip, pc]; decide)

/-- **K** on `InvSrc`: at the REQ/END entry with kind 2, the REQ frame of this record has
arrived. -/
theorem reqEntry_src : ReqEntrySrc := by
  intro h s w g active pc low
  have vis := (Pid1Entries.walk_src g.toInvariant g.src).live active
  have at_ : s.RIP.toNat = 0x400e89 := by rw [pc]; rfl
  rw [at_] at vis
  unfold Pid1Entries.Vis at vis
  rw [show Pid1Entries.locTable.lookup 0x400e89 = some .request from by decide] at vis
  exact MTruncate.ReqEntry.reqEntryArrival_at vis.1 low

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc
