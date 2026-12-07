import Hkdf.Proofs.ExpandFromPrk.InnerHash
import Hkdf.Proofs.ExpandFromPrk.OuterHash
import Hkdf.Proofs.Standard.Initialization.Hash
import ProvableZdr.Gate.CryptoBridge.Body.Hkdf
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
attribute [local instance] bodyBindings

theorem expandInnerHashRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
    Hkdf.Proofs.ExpandFromPrk.innerRows := by
  check_block_rows Hkdf.Proofs.ExpandFromPrk.innerRows

theorem expandOuterHashRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
    Hkdf.Proofs.ExpandFromPrk.outerRows := by
  check_block_rows Hkdf.Proofs.ExpandFromPrk.outerRows

theorem extractInnerHashRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
    Hkdf.Proofs.Standard.Initialization.innerRows := by
  check_block_rows Hkdf.Proofs.Standard.Initialization.innerRows

theorem extractOuterHashRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
    Hkdf.Proofs.Standard.Initialization.outerRows := by
  check_block_rows Hkdf.Proofs.Standard.Initialization.outerRows

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
