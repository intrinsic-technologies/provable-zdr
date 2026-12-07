import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxCrypto
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoPlacementParts

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser CallSetup Kept

/-- A measured crypto CALL leaves the saved RBX word outside its output.
Earlier machine states give the transfer history used to recover its operands. -/
theorem rbxCrypto_of_parts {h w im e ret} (inv : Invariant installed h e.before w)
    (parts : Parts h e.before) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (call : CryptoCall im e ret) :
    ∀ a, phaseRbxSlot.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  have transfers : PriorTransfers h := priorTransfers_of_machines inv (fun x mem => by
    obtain ⟨pre, tail, cut⟩ := List.append_of_mem mem
    exact (past cut).machine)
  exact rbxCrypto_of_nonScalar inv call (Pid1Stack.ClaimsJCopy.placement_of_parts inv parts past transfers call)

end ProvableZdr.Gate.Proof.Sub.MTruncate
