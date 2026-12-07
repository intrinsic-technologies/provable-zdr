import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryBoot
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenSite

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept Sub.Pid1OpenSites.Launch.OpenSite

private theorem openSite {h s w} (inv : Invariant installed h s w) (src : ReadSrc h s)
    (past : ReadPast h) : OInv h s := by
  have reached := inv.reached
  induction reached generalizing w with
  | boot _ loaded => exact oinv_boot loaded
  | @snoc hist before d after es _ step ih =>
    let e := Edge.mk before d after es
    obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist before v := by simpa only [List.take_left] using arch
    have old := past (pre := hist) (x := e) (tail := []) rfl
    have earlier : ReadPast hist := fun {p x t} cut =>
      past (pre := p) (x := x) (tail := t ++ [e]) (by simp [cut,e])
    have origin := ih prior old earlier
    have top := fnTop_of_parts inv src.parts (fun cut => (past cut).parts)
    by_cases own : ∃ i, d = .run i ∧ Control.selected before
    · obtain ⟨i,rfl,active⟩ := own
      rcases prior.endpoint.refined.machine.control active with gate | crypto
      · exact oinv_gate_of_parts prior old.parts top origin active gate step
      · exact oinv_crypto prior top origin crypto active step
    · exact oinv_nonOwn prior old.parts.machine top origin step (fun i hd sel => own ⟨i,hd,sel⟩)

/-- The session socket, successful connection, and empty input buffer at record ingress. -/
def RecordIngressRow : Prop :=
  ∀ {h s}, Boot.BootState h s → Control.selected s → s.RIP.toNat = 0x400b56 →
    (monAt installed h).session.pending = .empty ∧ ∃ ch : SessionFd,
      (Boot.Stage.sessionConnected ch.socket).Holds h ∧ ch.live installed s ∧
      ((s.regValue .r15).setWidth 32).toNat = ch.fd

end ProvableZdr.Gate.Proof.KfSigkill
