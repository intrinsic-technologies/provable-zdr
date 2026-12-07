import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Tag
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SetCondition
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackMove
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import P256.Proofs.Sec1.Decode.Result.Selection

set_option maxRecDepth 16384

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

private abbrev tagByteLoad : ScalarLoad := ⟨0x10e632,8,.sib 4 none 0 (.d32 156),8,0⟩
private abbrev validByteLoad : ScalarLoad := ⟨0x10e659,5,.sib 4 none 0 (.d8 72),8,1⟩
private abbrev validByteStore : ScalarStore := ⟨0x10e66a,3,.sib 4 none 0 .none,8,.move (.reg 0)⟩

/-- The decoder copies the affine result in nine REP iterations, masks its
validity byte and branches on the stored result. The 04 input fixes the
first branch, while the second branch follows the raw coordinate test. -/
theorem sec1_decoder_selection {h e ret state initial input f g n m j s t live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (decoder : DecoderEntry initial s input (returnBoundary initial)) (toT : Advances (returnBoundary initial) j initial t)
    (base : Sec1At v j 0x10e632 live) (frame : Decode.Frame s t) (ip : t.RIP = 0x10e632)
    (out : t.regValue .r15 = s.regValue .rdi) (zero : t.regValue .r12 = 0) (flag : UInt8)
    (tag : t.external[stackPtr s-156]? = some 4) (flagByte : t.external[stackPtr s-240]? = some flag) :
    let next : BitVec 64 := if Decode.Result.choice 4 flag.toBitVec = 0 then 0x10e6a8 else 0x10e676
    ∃ u, Advances (returnBoundary initial) 26 t u ∧ Decode.Frame s u ∧ u.RIP = next ∧
      u.regValue .r15 = s.regValue .rdi ∧
      (∀ i < 65, u.external[stackPtr s-232+BitVec.ofNat 64 i]? = t.external[stackPtr s-312+BitVec.ofNat 64 i]?) ∧
      Sec1At v (j+26) next := by
  intro next
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have pre : DecodePre s (returnBoundary initial) input := ⟨decoder.pre,decoder.inputBytes,decoder.length⟩
  obtain ⟨⟨a,five,ipA⟩,⟨r,eight,ipR,siR,diR,loop⟩,⟨b,seventeen,spB⟩,⟨c,twentyTwo,spC⟩,
    u,run,frameU,ipU,outU,copied⟩ :=
    Decode.Result.selection_exact pre frame ip out zero 4 flag tag flagByte (.inr (.inr (.inr (.inl rfl))))
  have located {k pc flags q} (atQ : Sec1At v k pc flags)
      (path : Advances (returnBoundary initial) k initial q) (sp : stackPtr q = stackPtr s-312) :
      StackPush.Located table (Sec1.inside e) _ _ _ _ _ k flags pc 552 :=
    ⟨atQ.paired,fun here => ⟨atQ.rip here,by
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      rw [sp,decoder.rsp,BitVec.sub_sub]; rfl⟩⟩
  have tagRead := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src tagByteLoad
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (located base toT frame.rsp)
    (displacement := 156) (offset := 396) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p1 : Sec1At v (j+1) 0x10e63a live := ⟨tagRead.paired,fun here => (tagRead.position here).1⟩
  have p2 : Sec1At v (j+2) 0x10e63d live := p1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 : Sec1At v (j+3) 0x10e640 live := p2.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p4 : Sec1At v (j+4) 0x10e643 := p3.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p5 : Sec1At v (j+5) 0x10e649 := p4.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 2) 2 4) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨a,toT.trans five,ipA⟩
  have p6 : Sec1At v (j+6) 0x10e64e := p5.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p7 : Sec1At v (j+7) 0x10e651 := p6.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p8 : Sec1At v (j+8) 0x10e656 := p7.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have stack := stackOfValid .sec1 valid
  have p17 : Sec1At v (j+17) 0x10e659 := by
    apply CopyRepeat.copyPhasePrefix (w := .sec1) key v rc ep call machine valid fp src .words
      (count := 9) ⟨_,rfl,rfl,rfl,rfl⟩ p8 (toT.trans eight) ipR loop.counter (fun _ => loop)
    · exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xe656 (by decide))
    · exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xe659 (by decide))
    · intro i hi
      have low := loop.srcLow
      have short : i < 72 := hi
      have index : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
      apply ScalarStore.watchFootprint fp src (keyResidentAtCall .sec1 v rc ep call fp)
      · rw [BitVec.toNat_add_of_lt (by rw [index]; omega),index]; omega
      · apply stackBytesInside .sec1 v call stack (offset := 552) (bytes := 72) (by decide) (by decide)
        refine ⟨i,short,?_⟩
        change r.regValue .rsi + _ = _
        rw [siR,decoder.rsp,BitVec.sub_sub]; rfl
    · intro i hi
      apply stackBytesInsideEntry (im := .p256) .sec1 v stack (offset := 472) (bytes := 72) (by decide) (by decide)
      refine ⟨i,hi,?_⟩
      change r.regValue .rdi + _ = _
      rw [diR,decoder.rsp,BitVec.sub_sub]; rfl
  have rd := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src validByteLoad
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (located p17 (toT.trans seventeen) spB)
    (displacement := 72) (offset := 480) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p18 : Sec1At v (j+18) 0x10e65e := ⟨rd.paired,fun here => (rd.position here).1⟩
  have p19 : Sec1At v (j+19) 0x10e661 := p18.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p20 : Sec1At v (j+20) 0x10e663 := p19.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p21 : Sec1At v (j+21) 0x10e666 := p20.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p22 := p21.conditionalMove32Rex key v rc ep call machine valid fp src (cc := 4) (dst := 0) (source := 12)
    rfl rfl rfl rfl (by decide) rfl
  have saved := Sec1.moveAtDepth key v rc ep call machine valid fp src validByteStore
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (located p22 (toT.trans twentyTwo) spC)
    (offset := 552) (displacement := 0) (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    (call_stack_avoids valid.choose_spec) (by decide) (by decide) (by decide)
  have p23 : Sec1At v (j+23) 0x10e66d := ⟨saved.paired,fun here => (saved.position here).1⟩
  have p24 : Sec1At v (j+24) 0x10e670 := p23.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p25 := sec1_compare_tag v rc ep call machine valid fp src (.inr rfl) (by decide)
    (p24.withStack src saved ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  exact ⟨u,run,frameU,ipU,outU,copied,p25.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 2 0x32) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨u,toT.trans run,ipU⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
