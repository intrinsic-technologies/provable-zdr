import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoHistory
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.KfSigkill
open Sub.Kept

instance : CryptoHistory SourceFacts where
  parts := parts_of_src
  earlier := src_prefix
  transfers src := src.extra.transfers

end ProvableZdr.Gate.Proof.KfSigkill
