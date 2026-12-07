import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEquation
import P256.Proofs.Ecdh.Normalize.Coordinates
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NormalizeBlocks
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhPush

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
open P256.Proofs.Field P256.Proofs.Program.FieldCall
attribute [local instance] bodyBindings

open Ecdh.Normalize

abbrev EcdhFieldMulRows := Sec1.FieldMultiplyRows

section
variable {h e ret outer initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
  (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
  (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp cursor in
private theorem productAfter {before tick s t count live} (provider : EcdhFieldMulRows)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t) (pre : Ecdh.Pre s (returnBoundary initial))
    (start : stackPtr s = stackPtr initial-512) (site : BinaryCallSite 3464 2056 0x113890 280)
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) 0x113890
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (atCall : EcdhAt v (tick+count) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) live) :
    MultiplyAfter s t (returnBoundary initial) count site (fun j _ => EcdhAt v (tick+j)
      (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False)) := by
  intro x y b toB frame rip src right out hx hy
  have pushed := ecdh_dh_push v rc ep call machine valid fp cursor enter (by omega) pre start (path.trans toB) frame row atCall
  obtain ⟨k,u,run,atU,result⟩ := multiply_tracked
    (atStep := fun j _ => EcdhAt v (tick+count+j) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False))
    pre.toCalleePre frame site (fun a one eff sp si dx di cp lhs rhs => by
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
      have dest := ecdh_nested_dest v call valid (bytes := 32) (reserve := 280) (reg di) stack (by decide) (by omega) (by omega)
      obtain ⟨n,u,run,result,val,after⟩ := provider x y .ecdh rfl args v rc ep call machine valid fp cursor
        ((path.trans toB).trans one) (nestedEntry pushed) ⟨cp,trivial,lhs,rhs⟩ (by
          intro r hr
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl | rfl
          · exact readL
          · exact readR) dest
      have retA : (returnBoundary a).rip = Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+(5 : BitVec 64) :=
        (callEffect_stack eff).1
      change EcdhAt v (tick+count+1+n) (returnBoundary a).rip (fun _ => False) at after
      exact ⟨n,u,run,result,val,by simpa only [retA,Nat.add_assoc] using after⟩)
    rip src right out hx hy
  exact ⟨k,u,run,by simpa only [Nat.add_assoc] using atU,result⟩

include v rc ep call machine valid fp cursor in
/-- Multiply the two projective coordinates by the inverse selected for this execution. -/
theorem ecdh_coordinates {before tick s t live point} (provider : EcdhFieldMulRows)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (base : EcdhAt v tick 0x100397 live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (state : Ecdh.Normalize.Selected s t (returnBoundary initial) point) :
    ∃ j u, Advances (returnBoundary initial) j t u ∧ EcdhAt v (tick+j) 0x100447 (fun _ => False) ∧
      Ecdh.Normalize.Coordinates s u (returnBoundary initial) point := by
  have xCall := ecdh_x_product_arguments v rc ep call machine valid fp cursor base path state.rip
    (by rw [state.rsp,start,BitVec.sub_sub]; rfl)
  obtain ⟨j,a,run,atA,x⟩ := Coordinates.x_product_with (atReturn := fun j _ => EcdhAt v (tick+j) (Extracted.textAddress+BitVec.ofNat 64 Coordinates.xSite.codeOffset+5) (fun _ => False)) pre.toCalleePre state
    (productAfter v rc ep call machine valid fp cursor provider enter past path pre start Coordinates.xSite
      (StackPush.register rfl rfl rfl) xCall)
  have yCall := ecdh_y_product_arguments v rc ep call machine valid fp cursor atA (path.trans run) x.rip
    (by rw [x.rsp,start,BitVec.sub_sub]; rfl)
  obtain ⟨k,u,tail,atU,out⟩ := y_product_with (atReturn := fun k _ => EcdhAt v (tick+j+k) (Extracted.textAddress+BitVec.ofNat 64 Coordinates.ySite.codeOffset+5) (fun _ => False)) pre.toCalleePre x
    (productAfter v rc ep call machine valid fp cursor provider enter (by omega) (path.trans run) pre start Coordinates.ySite
      (StackPush.register rfl rfl rfl) yCall)
  change EcdhAt v (tick+j+k) 0x100447 (fun _ => False) at atU
  exact ⟨j+k,u,run.trans tail,by simpa only [Nat.add_assoc] using atU,out⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
