import Hkdf.Proofs.ExpandFromPrk.LoadBodyArgs
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import ProvableZdr.Gate.CryptoBridge.Body.Hkdf

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.ExpandLoad
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Field (AdvanceTriple)
open Hkdf.Proofs.ExpandFromPrk CryptoBridge
attribute [local instance] bodyBindings

theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? loadBodyArgsRows := by
  check_block_rows loadBodyArgsRows

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.ExpandLoad
