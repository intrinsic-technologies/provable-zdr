import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeMemcpy
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimbTail

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Run the four limb calls from the same decoder invocation. The back edge
is taken after limbs zero through two, and the fourth limb falls out of the loop. -/
theorem readBe_loop {h e ret state initial input b start tick f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (head : SecretAt v tick 0x11914e) (path : Advances (returnBoundary initial) tick initial start)
    (pre : P256.Proofs.ReadBe.Pre b (returnBoundary initial))
    (rsp : stackPtr b = stackPtr initial - 224) (inputPtr : b.regValue .rdi = stackPtr initial - 144)
    (out : b.regValue .rdx = stackPtr initial - 176) (zero : P256.Proofs.ReadBe.LoopState b start input 0) :
    ∃ last, Advances (returnBoundary initial) 160 start last ∧ P256.Proofs.ReadBe.LoopState b last input 4 ∧
      SecretAt v (tick+160) 0x119170 := by
  have partialRun (limb : Nat) (bound : limb ≤ 4) : ∃ t, Advances (returnBoundary initial) (40*limb) start t ∧
      P256.Proofs.ReadBe.LoopState b t input limb ∧
      SecretAt v (tick+40*limb) (if limb < 4 then 0x11914e else 0x119170) := by
    induction limb with
    | zero => exact ⟨start,(advances_zero _ _ _).mpr rfl,zero,by simpa using head⟩
    | succ limb ih =>
      have small : limb < 4 := by omega
      obtain ⟨t, run, before, here⟩ := ih (by omega)
      simp only [small, ite_true] at here
      obtain ⟨u, marks, returned, store, step, next⟩ := P256.Proofs.ReadBe.loop_step_exact pre before small
      have toStart := path.trans run
      have callee := readBe_limb_call v rc ep call machine valid fp here toStart rsp marks
      have copied := readBe_limb_memcpy v rc ep call machine valid fp src callee toStart rsp inputPtr small marks returned
      have paired := readBe_limb_tail v rc ep call machine valid fp src copied toStart rsp out small returned store step next
      refine ⟨u,by simpa only [Nat.mul_succ] using run.trans step,next,?_⟩
      simpa only [Nat.mul_succ,Nat.add_assoc] using paired
  exact partialRun 4 (by decide)

end ProvableZdr.Gate.CryptoBridge.P256Body
