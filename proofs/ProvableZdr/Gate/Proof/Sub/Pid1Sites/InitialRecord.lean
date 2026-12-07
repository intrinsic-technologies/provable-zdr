import ProvableZdr.Gate.Contracts.Boot.RecordPrefix
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenSite
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # `InitialRecordAt` from the boot ledger

`InitialRecordAt` (`Machine/Cut/RestSources.lean`) asks for the three
`Boot.InitialRecordFacts` at the ACTIVE store `0x400b56`. Each comes from another supplier:

* `phase`, `session`: `Boot.BootLedger` (an `InvariantExtra` field) at the boot
  site. Its `BootState` has `phase`; `session` is a field still to be added.
  Stated here as `BootPhaseSession`.
* that `0x400b56` is still in the boot prefix (`BootSiteAtRecord`): **proved** here
  (`bootSiteAtRecord_of`) from the forward invariant `OpenSite.OInv` (in the main proof), whose
  `boot` field puts every PID-1 context in `bootPCs` at the `.boot` site; `0x400b56` is the last PC
  of `bootMain`.
* `tag`: `State.bootTag_holds`. Stated here as `BootTagAtRecord`.

`initialRecordAt_of` has `InitialRecordAt`'s exact binders, so the three plug in directly;
`initialRecordAt_of_parts` takes the engine's parts in place of `BootSiteAtRecord`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Sites
open Spec Spec.Gate LinuxUser

/-- **Premise (`Boot.BootLedger` projected).** In the boot prefix the monitor is in
`.attest` and no session byte has been emitted. -/
def BootPhaseSession : Prop :=
  ∀ {h s w}, Invariant installed h s w → siteAt h s = .boot →
    (monAt installed h).session.phase = .attest ∧ rawAt installed h = ByteArray.empty

/-- **Premise (`bootRow` + `entry_quiet`).** PID 1 selected at the ACTIVE store is
still in the boot prefix. -/
def BootSiteAtRecord : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x400b56 →
    siteAt h s = .boot

/-- **Premise (`State.bootTag_holds`).** The session tag byte is 0 at the ACTIVE
store. -/
def BootTagAtRecord : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x400b56 →
    bytesAt s 0x5510e0 (octets [0])

/-- **`BootSiteAtRecord`**, from the engine's parts. `OpenSite.oinv_of_inv` gives the forward
invariant at every reachable state; its `boot` field, at PID 1's live context, gives the site. -/
theorem bootSiteAtRecord_of (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s) :
    BootSiteAtRecord := by
  intro h s w inv sel pc
  have oinv := Sub.Pid1OpenSites.Launch.OpenSite.oinv_of_inv parts inv
  exact oinv.boot (LinuxUser.Machine.ThreadContext.capture s)
    (Or.inl (Control.activeContext sel.1 sel.2))
    (by show s.RIP.toNat ∈ Sub.Pid1OpenSites.Launch.OpenSite.bootPCs; rw [pc]; decide)

/-- `BootSiteAtRecord` at every reachable state. It rests on
`Invariant.sourceFacts` (through `Sub.Kept.parts_of_inv`). -/
theorem bootSiteAtRecord : BootSiteAtRecord :=
  bootSiteAtRecord_of Sub.Kept.parts_of_inv

/-- `InitialRecordAt` from its three suppliers' facts. -/
theorem initialRecordAt_of (ledger : BootPhaseSession) (site : BootSiteAtRecord)
    (tag : BootTagAtRecord) :
    ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
      s.RIP.toNat = 0x400b56 → Boot.InitialRecordFacts h s := by
  intro h s w inv _ sel pc
  obtain ⟨phase, session⟩ := ledger inv (site inv sel pc)
  exact ⟨tag inv sel pc, phase, session⟩

end ProvableZdr.Gate.Proof.Sub.Pid1Sites
