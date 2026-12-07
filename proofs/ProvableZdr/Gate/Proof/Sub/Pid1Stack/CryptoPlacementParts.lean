import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoRegisterPlacement
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSavedParts
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxParts

namespace ProvableZdr.Gate.Proof.Sub.Pid1Stack.ClaimsJCopy
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept KfSigkill

/-- Output placement at a non-scalar CALL, using the kept parts of its history. -/
theorem placement_of_parts {h w im e ret} (inv : Invariant installed h e.before w)
    (parts : Parts h e.before) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (transfers : PriorTransfers h) (call : CryptoCall im e ret) (ne : e.before.RIP ≠ 0x401547) :
    OutputInObject h e.before e.after im := by
  have rbx : CryptoRegs.RbxAnchorsFor CryptoParts :=
    fun inv src sel ip => SessionRbxParts.rbx_at inv src.current src.past sel ip
  let src : CryptoParts h e.before := ⟨parts, past, transfers⟩
  exact placement_of_regsAt inv call ne
    (regsAt_of_call rbx SealRestore.header_of_history inv src call ne)

end ProvableZdr.Gate.Proof.Sub.Pid1Stack.ClaimsJCopy
