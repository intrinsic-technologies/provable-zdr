import ProvableZdr.Gate.Contracts.CallSetup.PointFrame
import P256.Proofs.PublicPoint.Encoding
import P256.Proofs.SecretKeyFromBytes.Model

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser Crypto X86 Prelude P256.Spec.Program.Routines
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The accepted scalar and its preserved bytes are obtained at the earlier
scalar return for the first site, or from the saved session key for the second. -/
def PublicKeyCallersAt (h : List Edge) : Prop := ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat ∈ publicOp.sites →
    ∃ k : PointSite, (k = .firstPublic ∨ k = .secondPublic) ∧ s.RIP.toNat = k.pc ∧ PointPrefix k h s ∧
      PointDescriptors k s ∧ ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧
        bytesAt s (if k.pc = 0x40191a then 0x447a50 else 0x451040) sk

def PublicKeyCallers : Prop := ∀ {h}, PublicKeyCallersAt h

private theorem public_validity {sk : ByteArray} (acc : (Hpke.publicKey sk).isSome) :
    secretKeyPublicKey.arguments #[sk] = true ∧ secretKeyPublicKey.outputBytes #[sk] = 65 := by
  have ok : (Standards.SECG.ECC.Keys.decodeSecret Hpke.domain sk).isSome := by
    cases d : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain sk with
    | none => simp [Hpke.publicKey,Standards.SECG.ECC.Keys.publicKey,d] at acc
    | some _ => rfl
  have spec : (P256.Spec.Keys.secretOfBytes sk).isSome := ok
  rw [P256.Proofs.SecretKeyFromBytes.secretOfBytes_eq] at spec
  split at spec
  · rename_i valid
    have isScalar : P256.Spec.Arith.isNonZeroScalar sk = true := ok
    exact ⟨by simp [secretKeyPublicKey,P256.Spec.Functions.secretKeyPublicKeyArguments,P256.Spec.Arith.slices,isScalar],
      P256.Proofs.PublicPoint.publicKeyOfSecret_size _ valid.2.1 valid.2.2⟩
  · contradiction

theorem callSetup_publicKey_at_of_callers {h} (callers : PublicKeyCallersAt h) : SetupAt publicOp h := by
  intro e ret w _ inv sites call ip
  obtain ⟨k,which,pc,history,desc,sk,acc,size,read⟩ := callers inv (active call) sites
  have m := inv.endpoint.refined.machine
  have regs := history.registers inv call
  have heap := (desc.after m call pc).1
  have arity : reg e.after .rsi = 1 := regs.count.trans (by rcases which with rfl | rfl <;> rfl)
  have someArgs : publicOp.observed e.after sk := by
    rcases which with rfl | rfl
    all_goals exact public_observed (point_slice m call pc desc regs ⟨0,by decide⟩ size read) arity regs.capacity heap acc size
  refine ⟨trivial,⟨sk,someArgs⟩,?_⟩
  intro a obs
  obtain ⟨⟨count,seen,_,_⟩,_,accepted⟩ := obs
  obtain ⟨args,n⟩ := public_validity accepted
  rcases which with rfl | rfl
  all_goals
    apply point_valid m call pc ip desc regs [a] count seen args
    · change 8+secretKeyPublicKey.outputBytes #[a] ≤ 73
      omega
    · intro _
      change 8+secretKeyPublicKey.outputBytes #[a] = 73
      omega

theorem callSetup_publicKey_of_callers (callers : PublicKeyCallers) : Setup publicOp :=
  fun {_} => callSetup_publicKey_at_of_callers callers

end ProvableZdr.Gate.Proof.CallSetup
