import ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaceRows

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames

/-- The model-open site has no resident mapping which truncation could change. -/
theorem modelOpenKeepsSpaces : ModelOpenKeepsSpaces :=
  fun inv mi sites call _ nr _ _ =>
    Sub.MTruncate.PendingSpaces.keeps_of_open inv mi sites.prefixMachine sites.modelOwned sites.noLiveOpen call nr

theorem openReply : ForNumber 2 RowsSocketsDescriptions :=
  openReply_of_truncate modelOpenKeepsSpaces

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
