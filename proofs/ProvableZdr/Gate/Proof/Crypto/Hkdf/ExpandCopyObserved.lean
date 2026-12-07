import Hkdf.Proofs.NewExpand.Expand.CopyInvocation
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandMemcpy

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Attach the physical copies to the very return state used by the raw HMAC proof. -/
theorem copyObserved {e : Edge} {h ret state initial args s t tick pc back reg size depth reserve src dst}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (base : Covered v tick s) (ip : s.RIP = pc) (row : RegisterCall.Registered pc back reg)
    (target : (Operand.reg reg : Operand 64).read s = 0x2000dd60)
    (sp : stackPtr s = stackPtr initial - BitVec.ofNat 64 depth) (fit : depth+8 ≤ Wrapper.expand.stackBudget)
    (obs : NewExpand.Expand.CopyInvocation (returnBoundary initial) s t src dst size reserve)
    (low : size < 2^32) (read : ∀ j < size, v.watch (src+BitVec.ofNat 64 j))
    (out : ∀ a, (Component.mem dst size).Covers a → callFrame .expand e a.toNat) :
    ∃ n, Covered v n t := by
  obtain ⟨c,one,written,stack,pre,count,input,output,retRun⟩ := obs
  have push : pushAddr s = stackPtr initial - BitVec.ofNat 64 (depth+8) := by
    rw [pushAddr,sp,BitVec.sub_sub,BitVec.ofNat_add]
    rfl
  obtain ⟨other,paired,_⟩ := memcpyCall v facts base row ip target written one push (stack.trans push) fit pre count low
    (by change ∀ j < size, v.watch (c.regValue .rsi+BitVec.ofNat 64 j); rw [input]; exact read)
    (by change ∀ a, (Component.mem (c.regValue .rdi) size).Covers a → callFrame .expand e a.toNat; rw [output]; exact out)
  cases Option.some.inj (paired.1.symm.trans ((base.1.trans one).trans retRun))
  exact ⟨_,paired⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
