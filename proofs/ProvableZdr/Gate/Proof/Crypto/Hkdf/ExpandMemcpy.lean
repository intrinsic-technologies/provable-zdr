import ProvableZdr.Gate.Proof.Crypto.Hkdf.RegisterCall
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.Proof.Crypto.Hkdf.MemcpyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.Memory Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A register-indirect memcpy call in the expansion body, including its actual alignment-dependent
REP counts, pushed continuation, and copied bytes on the selected execution. -/
theorem memcpyCall {e : Edge} {h ret state initial args s c tick pc back reg size depth reserve}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (base : Covered v tick s) (row : RegisterCall.Registered pc back reg) (ip : s.RIP = pc)
    (target : (Operand.reg reg : Operand 64).read s = 0x2000dd60)
    (write : MemWritable s (pushAddr s) 8) (one : Advances (returnBoundary initial) 1 s c)
    (slot : pushAddr s = stackPtr initial-BitVec.ofNat 64 (depth+8))
    (stack : stackPtr c = stackPtr initial-BitVec.ofNat 64 (depth+8)) (fit : depth+8 ≤ Wrapper.expand.stackBudget)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd60 size size reserve)
    (length : c.regValue .rdx = BitVec.ofNat 64 size) (low : size < 2^32)
    (read : ∀ j < size, v.watch (rsi.read c+BitVec.ofNat 64 j))
    (out : ∀ a, (Component.mem (rdi.read c) size).Covers a → callFrame .expand e a.toNat) :
    ∃ t, Covered v (tick+1+memcpySteps c size) t ∧ CalleeResult c t (returnBoundary initial) size reserve ∧
      (∀ j < size, t.external[c.regValue .rdi+BitVec.ofNat 64 j]? = c.external[c.regValue .rsi+BitVec.ofNat 64 j]?) ∧
      AgreesExcept (Common.Memory.Copy.copyComponents c size ++ [.reg 4,.rip]) c t := by
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  have called : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) 0x2000dd60 GuardOp.live := by
    apply RegisterEffect.AtPC.advance src (base.atPC ip)
    intro r p k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans base.1)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,ready,held,_⟩ := RegisterCall.reached v facts src here row (cur.fullCPU.rip.symm.trans ip)
      (base.2.2 here) target (by decide) ⟨write.low,write.mem,write.tables⟩
      (fun _ hit => stackBytesInsideEntry (im := .hkdf) .expand v wrapper.stack fit (by omega : 8 ≤ depth+8) (slot ▸ hit)) i
    exact ⟨t,q,u,owned,ready,held.rip⟩
  have path := base.1.trans one
  have located : StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) GuardOp.live 0x2000dd60 (depth+8) := by
    refine ⟨called.paired,?_⟩
    intro r p k reached
    cases Option.some.inj (reached.rawAdvances.1.symm.trans path)
    exact ⟨pre.rip,stack⟩
  have paired := memcpyPrefix (w := .expand) (by decide) rfl v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src pre length low path stack fit read out located
  obtain ⟨t,elapsed,result,bytes,frame⟩ := (memcpy_with_ticks pre length low).1
  exact ⟨t,⟨path.trans elapsed,paired.paired⟩,result,bytes,frame⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
