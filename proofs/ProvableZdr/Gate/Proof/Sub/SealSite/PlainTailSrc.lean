import ProvableZdr.Gate.Proof.Sub.SealSite.PlainTail
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRowsSrc

/-! # The last stretch to the seal call on the source facts

`PlainTail.lean` with its rows and entries asked at states with source facts (`RowHoldsAt`,
`EntryAt`). The walk to the AES call runs over prefixes of the call's history
(`historyField_of_path_steps_when`, `Q g := ∃ rest, h = g ++ rest`), with its transfers and machine
invariants from the source facts' archive and the source facts at each walked state from
`prefix_src`. It needs no `GateTransferCoverage`. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.CryptoBridge ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept

/-- The machine invariants and classified transfers along a history with source facts. -/
theorem pastMachine_src {h s} (src : SourceFacts h s) : PastMachine h :=
  ⟨src.extra.transfers, fun x mem => by
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    exact (src.past split).1.1⟩

section
variable (f1 : RowHoldsAt F1) (noChild : EntryAt 0x403a61) (collected : EntryAt 0x405d66)
include f1 noChild collected

variable (k : RowHoldsAt K) (f2 : RowHoldsAt F2)
include k f2

end

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
