import ProvableZdr.Gate.CryptoBridge.Body.Hkdf
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import Hkdf.Proofs.ExpandFromPrk.Pack
import Hkdf.Proofs.Standard.Update.Prepare
import Hkdf.Proofs.Standard.Update.Long
import Hkdf.Proofs.Standard.Update.Load
import Hkdf.Proofs.Standard.Update.Blocks
import Hkdf.Proofs.Standard.Finalize.Setup
import Hkdf.Proofs.Standard.Finalize.Suffix.Rekey.Stages
import Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Pad.Copy
import Hkdf.Proofs.NewExpand.Expand.Positive.Save.Execution

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
attribute [local instance] bodyBindings

theorem ExpandFromPrk.Pack.layout_runRows_registered :
    _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
      Hkdf.Proofs.ExpandFromPrk.Pack.layout_runRows := by
  check_block_rows Hkdf.Proofs.ExpandFromPrk.Pack.layout_runRows

theorem Standard.Finalize.Suffix.Rekey.Stages.copy_runRows_registered :
    _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
      Hkdf.Proofs.Standard.Finalize.Suffix.Rekey.Stages.copy_runRows := by
  check_block_rows Hkdf.Proofs.Standard.Finalize.Suffix.Rekey.Stages.copy_runRows

theorem Standard.Finalize.Suffix.Outer.Prepare.Pad.Copy.runRows_registered :
    _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
      Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Pad.Copy.runRows := by
  check_block_rows Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Pad.Copy.runRows

theorem NewExpand.Expand.saveRunRows_registered :
    _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
      Hkdf.Proofs.NewExpand.Expand.saveRunRows := by
  check_block_rows Hkdf.Proofs.NewExpand.Expand.saveRunRows

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
