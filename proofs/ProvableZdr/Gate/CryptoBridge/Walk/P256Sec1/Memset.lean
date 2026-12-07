import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FillZero
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DiscardFlags
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn
import P256.Proofs.Sec1.Decode.Prepare.Prefix.EmptyFill

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Decode.Prepare
attribute [local instance] bodyBindings

/-- An uncompressed SEC1 input needs no padding. Execute all 21 memset
instructions, including the three zero-count REP stores and the nested RET. -/
theorem memsetEmpty {h e ret state initial input f g n m tick s depth reserve live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s) (base : Sec1At v tick 0x11c810 live)
    (pre : CalleePre s (returnBoundary initial) 0x11c810 0 0 reserve)
    (zero : (s.regValue .rsi).setWidth 32 = 0) (len : s.regValue .rdx = 0)
    (sp : stackPtr s = stackPtr initial - BitVec.ofNat 64 (depth+8)) (fits : depth+8 ≤ Wrapper.sec1.stackBudget) :
    ∃ t, Advances (returnBoundary initial) 21 s t ∧ CalleeResult s t (returnBoundary initial) 0 reserve ∧
      Sec1At v (tick+21) (returnBoundary s).rip := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  obtain ⟨⟨a,fourteen,_,countA⟩,⟨b,sixteen,_,countB⟩,⟨c,eighteen,_,countC⟩,z,twenty,pcZ,stZ⟩ := empty_fill_schedule pre zero len
  have p1 : Sec1At v (tick+1) 0x11c813 live := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 : Sec1At v (tick+2) 0x11c816 live := p1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 : Sec1At v (tick+3) 0x11c81a live := p2.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p4 : Sec1At v (tick+4) 0x11c824 live := p3.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p5 : Sec1At v (tick+5) 0x11c828 (fun _ => False) := p4.discardFlags key v rc ep call machine valid fp src
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
  have p6 : Sec1At v (tick+6) 0x11c82a (fun _ => False) := p5.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p7 : Sec1At v (tick+7) 0x11c82c := p6.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p8 : Sec1At v (tick+8) 0x11c82f := p7.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p9 : Sec1At v (tick+9) 0x11c832 := p8.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p10 : Sec1At v (tick+10) 0x11c836 := p9.guard key v rc ep call machine valid fp src
    (op := .cmov64 2 1 8) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl) (fun _ => rfl)
  have p11 : Sec1At v (tick+11) 0x11c839 := p10.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p12 : Sec1At v (tick+12) 0x11c83c := p11.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p13 : Sec1At v (tick+13) 0x11c840 (fun _ => False) := p12.discardFlags key v rc ep call machine valid fp src
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
  have p14 : Sec1At v (tick+14) 0x11c844 := p13.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p15 : Sec1At v (tick+15) 0x11c846 := fillZero v rc ep call machine valid fp src .byte (.inl ⟨rfl,.inl rfl⟩) p14 (path.trans fourteen) countA
  have p16 : Sec1At v (tick+16) 0x11c849 := p15.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p17 : Sec1At v (tick+17) 0x11c84c := fillZero v rc ep call machine valid fp src .word (.inr ⟨rfl,rfl⟩) p16 (path.trans sixteen) countB
  have p18 : Sec1At v (tick+18) 0x11c84f := p17.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p19 : Sec1At v (tick+19) 0x11c851 := fillZero v rc ep call machine valid fp src .byte (.inl ⟨rfl,.inr rfl⟩) p18 (path.trans eighteen) countC
  have p20 : Sec1At v (tick+20) 0x11c854 := p19.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨spZ,top,t,run,result⟩ := empty_fill_return pre stZ pcZ twenty
  have toZ := path.trans twenty
  have loc : StackPush.Located table (inside e) _ _ _ _ _ (tick+20) GuardOp.live 0x11c854 (depth+8) :=
    ⟨p20.paired, fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans toZ)
      exact ⟨pcZ,spZ.trans sp⟩⟩
  have done := HkdfRows.nestedReturn key v rc ep call machine valid fp src loc fits ⟨_,rfl,rfl⟩
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans toZ)
      rw [top]; exact inProgram_low pre.returnInProgram) (path.trans run) result.rip (by
      change stackPtr t = stackPtr initial - BitVec.ofNat 64 depth
      rw [show stackPtr t = stackPtr s + 8 from result.rsp,sp,BitVec.ofNat_add,← BitVec.sub_sub]
      exact BitVec.sub_add_cancel _ _)
  exact ⟨t,run,result,⟨done.paired,fun here => (done.position here).1⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
