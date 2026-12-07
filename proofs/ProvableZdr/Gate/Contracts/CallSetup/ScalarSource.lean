import ProvableZdr.Gate.Contracts.CallSetup.SetupPublicKey
import ProvableZdr.Gate.Contracts.CallSetup.ValidatorCopy

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser

/-- A prior successful validator return and the gate copy from its output.
The copy is a memory fact and makes no assumption about which scalar passed. -/
def CopiedScalar (h : List Edge) (s : KernelState) (dest : Nat) : Prop :=
  ValidatorSite.scalar.Copied h s dest

theorem CopiedScalar.accepted {h s w dest} (cut : CopiedScalar h s dest)
    (scalar : AtCall secretOp) (image : ImageCertificate .p256) (inv : Invariant installed h s w) :
    ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s dest sk := by
  obtain ⟨pre,call,body,first,tail,rfl,site,issued,entry,inside,returned,ok,copy⟩ := cut
  obtain ⟨cursor,atReturn⟩ := inv.prefix (pre ++ call :: body).length first (by simp)
  have prior : Invariant installed (pre ++ call :: body) first.before cursor := by simpa only [List.take_left] using atReturn
  obtain ⟨old,atCall⟩ := prior.prefix pre.length call (by simp)
  have before : Invariant installed pre call.before old := by simpa using atCall
  have pc : call.before.RIP.toNat ∈ secretOp.sites := by rw [site]; decide
  obtain ⟨sk,observed⟩ := (scalar.1 before.reached before pc issued entry).2.1
  have result := AtCall.resultOfHistory .secretKey scalar prior pc issued entry inside returned image sk observed
  obtain ⟨accepted,_,bytes⟩ := scalar_result result ok
  exact ⟨sk,accepted,observed.2,copy sk observed.2 bytes⟩

end ProvableZdr.Gate.Proof.CallSetup
