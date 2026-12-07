import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSavedParts
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealRestoreParts
import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoHistorySrc

namespace ProvableZdr.Gate.Proof.KfSigkill.SealRestore
open Spec Spec.Gate LinuxUser Sub.Kept

theorem header {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x403aaa) : s.regValue .r15 = 0x5510f1 :=
  header_of_history inv src sel ip

end ProvableZdr.Gate.Proof.KfSigkill.SealRestore
