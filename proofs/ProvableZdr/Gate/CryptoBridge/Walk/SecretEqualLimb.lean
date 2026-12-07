import ProvableZdr.Gate.CryptoBridge.Walk.EqualLimb
import ProvableZdr.Gate.CryptoBridge.Walk.SecretCompareRows

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

theorem secret_equal_limb {h e ret state initial input callee t j tick f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : SecretAt v tick 0x119290) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Equal.Pre callee (returnBoundary initial)) (st : Equal.LoopState callee t (returnBoundary initial) j)
    (sp : stackPtr callee = stackPtr initial-224) (di : callee.regValue .rdi = stackPtr initial-112)
    (dx : callee.regValue .rdx = stackPtr initial-216) (inside : j < 4) :
    ∃ u, Advances (returnBoundary initial) 8 t u ∧ Equal.LoopState callee u (returnBoundary initial) (j+1) ∧
      SecretAt v (tick+8) (if j+1 < 4 then 0x119290 else 0x1192aa) := by
  exact equalLimbRows (w := .secretKey) rfl v rc ep call machine valid fp src base path pre st
    (depth := 224) (leftDepth := 112) (rightDepth := 216) sp di dx (by decide) (by decide) inside

end ProvableZdr.Gate.CryptoBridge.P256Body
