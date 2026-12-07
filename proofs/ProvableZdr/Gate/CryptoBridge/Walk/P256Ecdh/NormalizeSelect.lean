import P256.Proofs.Ecdh.Normalize.Invert.Select
import P256.Proofs.Ecdh.Normalize.Finish.Select
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.FieldSelect
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program P256.Proofs.Program.FieldCall
open Ecdh.Normalize
attribute [local instance] bodyBindings

private theorem inverseSelectRegisters (live : StatusFlag → Prop) : RegisterEffect.Sequence table 5 0x10037d live 0x100392 live := by
  apply RegisterEffect.Sequence.cons (target := 0x100385) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10038a) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10038d) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100390) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100392) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

private theorem xSelectRegisters (live : StatusFlag → Prop) : RegisterEffect.Sequence table 3 0x1004bb live 0x1004c5 live := by
  apply RegisterEffect.Sequence.cons (target := 0x1004c0) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1004c3) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1004c5) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

private theorem ySelectRegisters (live : StatusFlag → Prop) : RegisterEffect.Sequence table 4 0x1004ca live 0x1004e1 live := by
  apply RegisterEffect.Sequence.cons (target := 0x1004d2) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1004da) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1004df) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1004e1) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

section
variable {h e ret outer initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
  (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
  (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
include v rc ep call machine valid fp cursor in
private theorem selectAfter {before tick s t count live} (provider : EcdhFieldSelectRows)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t) (pre : Ecdh.Pre s (returnBoundary initial))
    (start : stackPtr s = stackPtr initial-512) (site : BinaryCallSite 3464 2056 0x114380 128)
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) 0x114380
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (atCall : EcdhAt v (tick+count) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) live) :
    SelectAfter s t (returnBoundary initial) count site (fun j _ => EcdhAt v (tick+j)
      (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False)) := by
  intro x y choice a run frame rip src rhs dst left right bit
  obtain ⟨k,u,called,result,after⟩ := ecdh_field_select provider v rc ep call machine valid fp cursor site row atCall
    (path.trans run) enter (by omega) pre frame start rip src rhs dst left right bit
  exact ⟨1+k,u,called,result,by simpa only [Nat.add_assoc] using after⟩

include v rc ep call machine valid fp cursor in
theorem ecdh_select_inverse {before tick s t live point} (provider : EcdhFieldSelectRows)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (base : EcdhAt v tick 0x100355 live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (state : Inverted s t (returnBoundary initial) point) :
    ∃ j u, Advances (returnBoundary initial) j t u ∧ EcdhAt v (tick+j) 0x100397 (fun _ => False) ∧
      Ecdh.Normalize.Selected s u (returnBoundary initial) point := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have sp : stackPtr t = stackPtr initial-2568 := by rw [state.rsp,start,BitVec.sub_sub]; rfl
  have p0 := ecdh_locate v base path state.rip (depth := 2568) sp
  have p1 := ecdh_stack_move v rc ep call machine valid fp cursor ⟨0x100355,9,.sib 4 none 0 (.d8 40),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p0 (disp := 40) (off := 2528)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p2 := ecdh_stack_move v rc ep call machine valid fp cursor ⟨0x10035e,9,.sib 4 none 0 (.d8 32),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p1 (disp := 32) (off := 2536)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p3 := ecdh_stack_move v rc ep call machine valid fp cursor ⟨0x100367,9,.sib 4 none 0 (.d8 24),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p2 (disp := 24) (off := 2544)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p4 := ecdh_stack_move v rc ep call machine valid fp cursor ⟨0x100370,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p3 (disp := 16) (off := 2552)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p5 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp cursor
    ⟨0x100379,4,.sib 4 none 0 (.d8 112),32,5⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p4
    (displacement := 112) (offset := 2456) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have a5 : EcdhAt v (tick+5) 0x10037d live := ⟨p5.paired,fun here => (p5.position here).1⟩
  have atCall := (inverseSelectRegisters live).run key v rc ep call machine valid fp cursor a5
  change EcdhAt v (tick+10) (Extracted.textAddress+BitVec.ofNat 64 selectSite.codeOffset) live at atCall
  exact select_inverse_with (atReturn := fun j _ => EcdhAt v (tick+j) (Extracted.textAddress+BitVec.ofNat 64 selectSite.codeOffset+5) (fun _ => False)) pre.toCalleePre state
    (selectAfter v rc ep call machine valid fp cursor provider enter past path pre start selectSite
      (StackPush.register rfl rfl rfl) atCall)

include v rc ep call machine valid fp cursor in
theorem ecdh_select_xy {before tick s t live point} (provider : EcdhFieldSelectRows)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (base : EcdhAt v tick 0x1004bb live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (state : Finish.Prepared s t (returnBoundary initial) point) :
    ∃ j u, Advances (returnBoundary initial) j t u ∧ EcdhAt v (tick+j) 0x1004e6 (fun _ => False) ∧
      Finish.Selected s u (returnBoundary initial) (if decide (point.z ≠ 0) then
        point.x * Standards.SECG.ECC.Curve.inverse Operations.domain.p point.z % Operations.domain.p else 0) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have xCall := (xSelectRegisters live).run key v rc ep call machine valid fp cursor base
  obtain ⟨j,a,run,atA,fx⟩ := Finish.select_x_with (atReturn := fun j _ => EcdhAt v (tick+j) (Extracted.textAddress+BitVec.ofNat 64 Finish.firstSite.codeOffset+5) (fun _ => False)) pre.toCalleePre state
    (selectAfter v rc ep call machine valid fp cursor provider enter past path pre start Finish.firstSite
      (StackPush.register rfl rfl rfl) xCall)
  have yCall := (ySelectRegisters _).run key v rc ep call machine valid fp cursor atA
  obtain ⟨k,u,tail,atU,fy⟩ := Finish.select_y_with (atReturn := fun k _ => EcdhAt v (tick+j+k) (Extracted.textAddress+BitVec.ofNat 64 Finish.secondSite.codeOffset+5) (fun _ => False)) pre.toCalleePre fx
    (selectAfter v rc ep call machine valid fp cursor provider enter (by omega) (path.trans run) pre start Finish.secondSite
      (StackPush.register rfl rfl rfl) yCall)
  change EcdhAt v (tick+j+k) 0x1004e6 (fun _ => False) at atU
  exact ⟨j+k,u,run.trans tail,by simpa only [Nat.add_assoc] using atU,fy⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
