import ProvableZdr.Gate.Proof.Crypto.KeyReturn
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady

namespace ProvableZdr.Gate.CryptoBridge.StackReturn
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Preserve each supplied live flag across an inner or outer RET. The
readiness proofs and all three physical effects have the same successors
as the owned cursor transition. -/
theorem reached {w r p k b watch inside f g n m live} (key : (operation w).2.image ≠ .aesGcm)
    (cur : KeyCursor b watch f g n m r p k) {row} (found : (keyBodyTable w key).lookup k.RIP.toNat = some row)
    (encoding : row.bytes = [0xc3]) (full : KeyImageLoaded w r) (small : KeyImageLoaded w p)
    (text : ExecutableText (LinuxUserProofs.Memory.space k.external) k.external.backing w.text)
    (ref : KernelData.UserExecution k.external pid1) (selected : k.external.userExecution? pid1 = some ref)
    (ready : KeyReady live r p k) (slot : ∀ j < 8, watch (stackPtr k + BitVec.ofNat 64 j))
    (low : (stackPtr k).toNat+8 ≤ 2^32) (target : (stackTop k).toNat < 2^32) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) b watch inside r p k i t q u ∧ KeyReady live t q u ∧
      t.RIP = stackTop k ∧ stackPtr t = stackPtr k+8 ∧
      (retEffect r).Holds r t ∧ (retEffect p).Holds p q ∧ (retEffect (attemptState k i.bits)).Holds k u := by
  obtain ⟨t,q,u,owned,left,right,ip,sp⟩ := keyReturnEffects key cur found encoding full small text ref
    selected ready.ram ready.shadow ready.kernel ready.flags ready.shadowFlags slot low target i
  have re : row.ramEffect = retEffect := by simpa only [StackAgreement, encoding, ite_true] using row.ramStack
  have ke : row.effect = retEffect := by simpa only [BodyRule.StackAgrees, StackAgreement, encoding, ite_true] using row.stack
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,ip,sp,
    re ▸ left.ramHeld, re ▸ right.ramHeld, ke ▸ left.kernelHeld⟩

end ProvableZdr.Gate.CryptoBridge.StackReturn
