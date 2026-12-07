import ProvableZdr.Gate.Proof.Sub.PostForkRows.SitesSrc
import ProvableZdr.Gate.Proof.Sub.PostForkRows.ParentCloseSrc

/-! # `PostForkSilentAt`, closed

`postForkSilent_of_close` (`SitesSrc.lean`) with the closed descriptors of `parentCloseSite_src`
(`ParentCloseSrc.lean`). Below `Machine/HistoryInduction`, with no premise. -/

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows

/-- Post-fork read, close, kill, sleep and wait edges leave the wire and NSM log quiet, at every
state with source facts. -/
theorem postForkSilent_at : PostForkSilentAt :=
  postForkSilent_of_close parentCloseSite_src

end ProvableZdr.Gate.Proof.Sub.PostForkRows
