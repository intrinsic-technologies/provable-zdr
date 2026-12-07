import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineField
import P256.Proofs.Ecdh.Initial.SelectEntry
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhPush

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
open P256.Proofs.Field P256.Proofs.Program.FieldCall
attribute [local instance] bodyBindings

abbrev EcdhFieldSelectRows := Sec1.FieldSelectRows

/-- Invoke the shared field selector for one projective coordinate. Both operands are
covered by the caller's watched stack and the return carries the coordinate's value. -/
theorem ecdh_field_select {h e ret outer initial args f g n m before tick s t live x y} {select : Bool}
    (provider : EcdhFieldSelectRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (site : BinaryCallSite 3464 2056 0x114380 128)
    (registered : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) 0x114380
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (base : EcdhAt v tick (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) live)
    (path : Advances (returnBoundary initial) tick initial t) (enter : Advances (returnBoundary initial) before initial s)
    (past : before ≤ tick) (pre : Ecdh.Pre s (returnBoundary initial)) (st : Ecdh.Frame s t)
    (start : stackPtr s = stackPtr initial-512) (rip : t.RIP = Extracted.textAddress+BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi=stackPtr s-BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx=stackPtr s-BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi=stackPtr s-BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s-BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s-BitVec.ofNat 64 site.rightOffset) y)
    (choice : (t.regValue .rcx).setWidth 8 = if select then 1 else 0) :
    ∃ n u, Advances (returnBoundary initial) (1+n) t u ∧ Ecdh.Initial.SelectResult s t u (returnBoundary initial)
      (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) site.layout.outputOffset (if select then y else x) ∧
      EcdhAt v (tick+1+n) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False) := by
  obtain ⟨a,one,ready,eff,cp,sp,si,dx,di,lhs,rhs,bit⟩ := Ecdh.Initial.select_entry pre st site rip input right output hx hy choice
  have pushed := ecdh_dh_push v rc ep call machine valid fp cursor enter past pre start path st registered base
  have reg {r : Syntax.Reg} {off : Nat} (eq : a.regValue r = stackPtr s-BitVec.ofNat 64 off) :
      a.regValue r = stackPtr initial-BitVec.ofNat 64 (512+off) := by
    rw [eq,start,BitVec.sub_sub,BitVec.ofNat_add]
    rfl
  have stack : stackPtr a = stackPtr initial-2576 := by rw [sp,start,BitVec.sub_sub]; rfl
  have inBound := site.layout.inputAbove
  have outBound := site.layout.outputAbove
  have rightBound := site.rightAbove
  rw [site.stack] at inBound outBound
  have readL := ecdh_nested_reads v rc ep call valid fp cursor (bytes := 32) (reg si) (by omega) (by omega)
  have readR := ecdh_nested_reads v rc ep call valid fp cursor (bytes := 32) (reg dx) (by omega) (by omega)
  have dest := ecdh_nested_dest v call valid (bytes := 32) (reserve := 128) (reg di) stack (by decide) (by omega) (by omega)
  obtain ⟨n,u,run,result,val,after⟩ := provider select x y .ecdh rfl args v rc ep call machine valid fp cursor
    (path.trans one) (nestedEntry pushed) ⟨cp,bit,lhs,rhs⟩ (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact readL
      · exact readR) dest
  have returnPC : (returnBoundary a).rip = Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+(5 : BitVec 64) :=
    (callEffect_stack eff).1
  exact ⟨n,u,one.trans run,Ecdh.Initial.select_return pre st site one ready eff di result val,returnPC ▸ after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
