import ProvableZdr.Gate.Proof.Crypto.Hkdf.InvocationRows
import Hkdf.Proofs.Common.CallFrame.Slots

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.StackSlots Spec Spec.Gate
attribute [local instance] bodyBindings

abbrev Covered {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (s : RamState) :=
  Advances (returnBoundary initial) tick initial s ∧ PairedPrefix HkdfBody.table (callFrame .expand e)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick GuardOp.live

theorem stackByte {e ret initial offset size a} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (stk : Stack.Valid initial 2648) (below : offset ≤ 2648) (above : size ≤ offset)
    (hit : (slotRegion initial offset size).Contains a) : callFrame .expand e a := by
  have start := Common.CallFrame.stack_sub_toNat stk below
  have room : 2648 ≤ (stackPtr initial).toNat := stk.2.2.1
  change (stackPtr initial - BitVec.ofNat 64 offset).toNat ≤ a ∧
    a < (stackPtr initial - BitVec.ofNat 64 offset).toNat + size at hit
  rw [start] at hit
  have sp : stackPtr initial = stackPtr e.after := v.registers .rsp
  apply Or.inr ∘ Or.inl
  change (stackPtr e.after).toNat - 2648 ≤ a ∧ a < (stackPtr e.after).toNat
  rw [← sp]
  omega

theorem Covered.atPC {e : Edge} {initial tick s pc} {v : EntryView e.after initial}
    (covered : Covered v tick s) (ip : s.RIP = pc) :
    RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick pc GuardOp.live := by
  refine ⟨covered.2,?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans covered.1)
  exact ip

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
