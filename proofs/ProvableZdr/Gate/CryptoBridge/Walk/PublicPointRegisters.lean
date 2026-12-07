import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.Tracking
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointFrame

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open P256.Proofs.Projective.Multiply.Machine.Basepoint.Table
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

namespace BasepointRegisterBlock

/-- Every row in these blocks reads only general-purpose registers and preserves
the incoming status flags. The table supplies its actual fallthrough and writes. -/
theorem rows (block : BasepointRegisterBlock) (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table block.span.2.2 block.span.1 live block.span.2.1 live := by
  cases block <;>
    repeat' first
      | exact RegisterEffect.Sequence.stop
      | apply RegisterEffect.Sequence.cons (action := .keep) (after := live)
          (by check_register_row) (fun _ h => h)

end BasepointRegisterBlock
end ProvableZdr.Gate.CryptoBridge.P256Body
