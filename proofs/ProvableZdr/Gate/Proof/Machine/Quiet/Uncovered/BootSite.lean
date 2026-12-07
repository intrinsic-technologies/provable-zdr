import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenSite
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # The boot ledger at the record ingress `0x400b56`

The selected boot PCs are in the boot site (`OInv.boot`, the forward invariant of
`Sub.Pid1OpenSites.Launch.OpenSite`), so the source facts' boot ledger (`InvariantExtra.bootLedger`)
gives `Boot.BootState` there. `open_site` is T49's `KfSigkill.openSite` (private in
`ReadBootLedger.lean`) taken from `SourceFacts` in place of `ReadSrc`/`ReadPast`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.BootSite
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept Sub.Pid1OpenSites.Launch.OpenSite

/-- `OInv` at every source (T49's `openSite` from `SourceFacts`). -/
theorem open_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : OInv h s := by
  have reached := inv.reached
  induction reached generalizing w with
  | boot _ loaded => exact oinv_boot loaded
  | @snoc hist before d after es _ step ih =>
    let e := Edge.mk before d after es
    obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist before v := by simpa only [List.take_left] using arch
    have old : SourceFacts hist before := src_prefix (pre := hist) (e := e) (tail := []) src (by simp [e])
    have origin := ih prior old
    have top := fnTop_of_parts inv (parts_of_src src) (fun cut => parts_of_src (src_prefix src cut))
    by_cases own : ∃ i, d = .run i ∧ Control.selected before
    · obtain ⟨i,rfl,active⟩ := own
      rcases prior.endpoint.refined.machine.control active with gate | crypto
      · exact oinv_gate_of_parts prior (parts_of_src old) top origin active gate step
      · exact oinv_crypto prior top origin crypto active step
    · exact oinv_nonOwn prior old.machine top origin step (fun i hd sel => own ⟨i,hd,sel⟩)

/-- The boot ledger's state at the selected record ingress `0x400b56`. -/
theorem ingress_state {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400b56) : Boot.BootState h s :=
  src.extra.bootLedger ((open_site inv src).boot _ (here_capture sel)
    (by change s.RIP.toNat ∈ bootPCs; rw [pc]; decide))

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.BootSite
