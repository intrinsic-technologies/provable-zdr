import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderSelection
import ProvableZdr.Gate.CryptoBridge.Walk.StackStore
import P256.Proofs.Sec1.Decode.Result.Tail

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

private abbrev resultTag : ScalarStore := ⟨0x10e693,3,.base 7 .none,64,.move (.reg 0)⟩

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
private theorem decoder_store_tag {j s w} (base : Sec1At v j 0x10e693) (path : Advances (returnBoundary initial) j initial w)
    (decoder : DecoderEntry initial s input (returnBoundary initial)) (dst : w.regValue .rdi = s.regValue .rdi) :
    Sec1At v (j+1) 0x10e696 := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  apply RegisterEffect.AtPC.stackMove64 key v rc ep call machine valid fp src resultTag base
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl rfl (offset := 232)
    ⟨w,path,(BitVec.add_zero _).trans (dst.trans decoder.destination)⟩
    (fun a hit page => call_stack_avoids valid.choose_spec a hit (.inr page)) (by decide) (by decide)

include v rc ep call machine valid fp src in
/-- The rejection path sets the invalid tag and jumps to the decoder's common store. -/
theorem sec1_decoder_failure_tail {j s t} (decoder : DecoderEntry initial s input (returnBoundary initial))
    (path : Advances (returnBoundary initial) j initial t) (base : Sec1At v j 0x10e6a8)
    (st : Decode.Frame s t) (ip : t.RIP = 0x10e6a8) (out : t.regValue .r15 = s.regValue .rdi) :
    ∃ u, Advances (returnBoundary initial) 4 t u ∧ Decode.Frame s u ∧ u.RIP = 0x10e696 ∧
      PublicKeyResultAt u (s.regValue .rdi) none ∧ Sec1At v (j+4) 0x10e696 := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have pre : DecodePre s (returnBoundary initial) input := ⟨decoder.pre,decoder.inputBytes,decoder.length⟩
  obtain ⟨⟨w,three,dst⟩,u,four,frame,ipU,value,_⟩ := Decode.Result.failure_tail_exact pre st ip out
  have p1 : Sec1At v (j+1) 0x10e6ad := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 : Sec1At v (j+2) 0x10e6b0 := p1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 : Sec1At v (j+3) 0x10e693 := p2.guard key v rc ep call machine valid fp src
    (op := .branch .jump 2 ((0xe1 : BitVec 8).signExtend 64))
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) (fun _ => rfl)
  exact ⟨u,four,frame,ipU,value,decoder_store_tag v rc ep call machine valid fp src p3 (path.trans three) decoder dst⟩

include v rc ep call machine valid fp src in
/-- Write the affine representation and its presence tag in the decoder's return value. -/
theorem sec1_decoder_success_tail {j s t x y} (decoder : DecoderEntry initial s input (returnBoundary initial))
    (path : Advances (returnBoundary initial) j initial t) (base : Sec1At v j 0x10e676)
    (st : Decode.Frame s t) (ip : t.RIP = 0x10e676) (out : t.regValue .r15 = s.regValue .rdi)
    (point : AffineAt t (stackPtr s-232) (.affine x y)) :
    ∃ u, Advances (returnBoundary initial) 16 t u ∧ Decode.Frame s u ∧ u.RIP = 0x10e696 ∧
      PublicKeyResultAt u (s.regValue .rdi) (some (.affine x y)) ∧ Sec1At v (j+16) 0x10e696 := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have pre : DecodePre s (returnBoundary initial) input := ⟨decoder.pre,decoder.inputBytes,decoder.length⟩
  obtain ⟨⟨r,three,ipR,si,di,loop⟩,⟨w,fifteen,dst⟩,u,sixteen,frame,ipU,value,_⟩ :=
    Decode.Result.success_tail_exact pre st ip out point
  have p1 : Sec1At v (j+1) 0x10e67a := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 : Sec1At v (j+2) 0x10e67f := p1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 : Sec1At v (j+3) 0x10e684 := p2.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have stack := stackOfValid .sec1 valid
  have p12 : Sec1At v (j+12) 0x10e687 := by
    apply CopyRepeat.copyPhasePrefix (w := .sec1) key v rc ep call machine valid fp src .words
      (count := 9) ⟨_,rfl,rfl,rfl,rfl⟩ p3 (path.trans three) ipR loop.counter (fun _ => loop)
    · exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xe684 (by decide))
    · exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xe687 (by decide))
    · intro i hi
      have low := loop.srcLow
      have short : i < 72 := hi
      have idx : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
      apply ScalarStore.watchFootprint fp src (keyResidentAtCall .sec1 v rc ep call fp)
      · rw [BitVec.toNat_add_of_lt (by rw [idx]; omega),idx]; omega
      · apply stackBytesInside .sec1 v call stack (offset := 472) (bytes := 72) (by decide) (by decide)
        refine ⟨i,short,?_⟩
        change r.regValue .rsi + _ = _
        rw [si,decoder.rsp,BitVec.sub_sub]; rfl
    · intro i hi
      apply stackBytesInsideEntry (im := .p256) .sec1 v stack (offset := 224) (bytes := 72) (by decide) (by decide)
      refine ⟨i,hi,?_⟩
      change r.regValue .rdi + _ = _
      rw [di,decoder.destination]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  have p13 : Sec1At v (j+13) 0x10e68a := p12.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p14 : Sec1At v (j+14) 0x10e68c := p13.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p15 : Sec1At v (j+15) 0x10e693 := p14.guard key v rc ep call machine valid fp src
    (op := .branch .jump 2 5) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) (fun _ => rfl)
  exact ⟨u,sixteen,frame,ipU,value,decoder_store_tag v rc ep call machine valid fp src p15 (path.trans fifteen) decoder dst⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
