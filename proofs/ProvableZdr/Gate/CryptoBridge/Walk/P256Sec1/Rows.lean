import ProvableZdr.Gate.CryptoBridge.Walk.P256Initialized
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Serializer
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Affine
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderEpilogue
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderTail
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderReturn
import ProvableZdr.Gate.CryptoBridge.Walk.ReturnPrefix
import P256.Proofs.Sec1.Decode.Result

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- The observed 04 tag fixes the first decoder decision. The second decision
agrees with the public-key model for canonical and rejected coordinates. -/
theorem sec1_return_of_nested (affine : UncompressedAffineRows) (serializer : SerializerRows)
    {h e ret state initial input f g n m} (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = sec1Op.entry) (machine : MachineReady initial) (valid : sec1Op.valid initial input)
    (obs : sec1Op.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ fuel, Sec1Returned v fuel := by
  obtain ⟨s,j,t,entered,earlier,decoder,toT,hist,st,ip,out,zero,point,tag,base⟩ :=
    sec1_after_affine affine v rc ep call entry machine valid obs fp src
  have flag := Decode.affine_validity_byte point
  have tag4 : input.data[0]?.getD 0 = 4 := by rw [obs.2.2]; rfl
  rw [tag4] at tag
  obtain ⟨u,selected,stU,ipU,outU,copied,pU⟩ :=
    sec1_decoder_selection v rc ep call machine valid fp src decoder toT base st ip out zero
      (Decode.Result.validityFlag (P256.Spec.Points.decodePoint input)) tag flag
  have choice := Decode.Result.choice_correct (bytes := input) (.inr (.inr obs.2))
  rw [tag4] at choice
  change Decode.Result.choice 4 (Decode.Result.validityFlag (P256.Spec.Points.decodePoint input)).toBitVec = _ at choice
  rw [choice] at ipU pU
  have toU := toT.trans selected
  have conclude {fuel z} (localPath : Advances (returnBoundary initial) fuel u z) (frame : Decode.Frame s z)
      (rip : z.RIP = 0x10e696) (res : PublicKeyResultAt z (s.regValue .rdi) (P256.Spec.Points.decodePublicKey input))
      (paired : Sec1At v (j+26+fuel) 0x10e696) : ∃ count, Sec1Returned v count := by
    obtain ⟨before,raw⟩ := hist
    have toZ := toU.trans localPath
    obtain ⟨final,seven,returned,represented,pairedFinal⟩ := sec1_decoder_epilogue v rc ep call machine valid fp src decoder
      entered (by omega) toZ ⟨_,(raw.trans selected).trans localPath⟩ frame rip paired res
    exact sec1_finish_decoder serializer v rc ep call machine valid fp src decoder returned (toZ.trans seven) pairedFinal represented
  cases decoded : P256.Spec.Points.decodePublicKey input with
  | none =>
    simp [decoded] at ipU pU
    obtain ⟨z,run,frame,rip,value,paired⟩ := sec1_decoder_failure_tail v rc ep call machine valid fp src decoder toU pU stU ipU outU
    exact conclude run frame rip (by rw [decoded]; exact value) paired
  | some p =>
    obtain ⟨x,y,rfl⟩ := decodePublicKey_some_affine decoded
    simp [decoded] at ipU pU
    have original : AffineAt t (stackPtr s-312) (.affine x y) := by
      rw [decodePublicKey_affine.mp decoded] at point
      exact point.1
    obtain ⟨z,run,frame,rip,value,paired⟩ := sec1_decoder_success_tail v rc ep call machine valid fp src decoder toU pU stU ipU
      outU (original.of_bytes_eq copied)
    exact conclude run frame rip (by rw [decoded]; exact value) paired

/-- The outer gate wrapper through its own RET, using the shared serializer and
the physical uncompressed affine decoder at the internal CALL. -/
theorem sec1KeyRowsOfAffine (_projectiveLoop : ProjectiveLoopRows) (affine : UncompressedAffineRows) :
    KeyRowsFor .sec1 table := by
  apply KeyRowsFor.ofReturnPrefix (w := .sec1) (by decide)
  intro input h e ret state initial v rc ep call entry _ obs machine valid fp
  obtain ⟨_,_,run⟩ := Proof.Crypto.sec1Decode.1 initial input machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .sec1 input (by decide) v rc ep call machine valid fp run
  obtain ⟨fuel,final,ran,rows⟩ := sec1_return_of_nested affine serializerRows v rc ep call entry machine valid obs fp src
  exact ⟨fuel,final,GuardOp.live,ran,rows⟩

/-- The complete SEC1 wrapper. Shared field operations use the nested gate
contract at their actual CALL targets. -/
theorem sec1KeyRows (projectiveLoop : ProjectiveLoopRows)
    (convert : Sec1.CoordinateMontgomeryRows) (select : Sec1.FieldSelectRows)
    (multiply : Sec1.FieldMultiplyRows) (add : Sec1.FieldAdditionRows) (equal : Sec1.FieldEqualityRows) :
    KeyRowsFor .sec1 table :=
  sec1KeyRowsOfAffine projectiveLoop (uncompressedAffineRows convert select multiply add equal)

end ProvableZdr.Gate.CryptoBridge.P256Body
