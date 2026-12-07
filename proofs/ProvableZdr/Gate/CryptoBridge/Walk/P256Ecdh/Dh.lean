import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.LoopEntry
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NormalizeProduct
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NormalizeCopies
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NormalizeSelect
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NormalizeUnary
import P256.Proofs.Ecdh.Normalize.Finish.Output.Prepare

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Execute the DH routine through its own RET and recover the peer-visible x-coordinate. -/
theorem ecdh_dh_run {h e ret outer initial args f g n m tick s d peer live}
    (fieldSelect : EcdhFieldSelectRows) (pointAdd : EcdhPointAddRows) (radix : EcdhRadixRows)
    (loopRows : ProjectiveLoopRows) (inverse : EcdhInverseRows) (mul : EcdhFieldMulRows) (fromMont : EcdhFromMontgomeryRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x100000 live) (entry : Advances (returnBoundary initial) tick initial s)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (input : s.regValue .rsi = stackPtr initial-160) (pointAddr : s.regValue .rdx = stackPtr initial-336)
    (out : s.regValue .rdi = stackPtr initial-504) (scalar : SecretKeyFromBytes.Scalar.Nat256At s (s.regValue .rsi) d)
    (affine : Sec1.AffineAt s (s.regValue .rdx) peer)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome) :
    ∃ k u, Advances (returnBoundary initial) k s u ∧ CalleeResult s u (returnBoundary initial) 32 3464 ∧
      (registerRegion s .rdi 32).HasBytes u.external
        (Points.xBytes (Projective.Multiply.model (ProjectiveWrapper.Decode.projective peer) d).toAffine) ∧
      EcdhAt v (tick+k) (returnBoundary s).rip (fun _ => False) := by
  obtain ⟨k₁,a,sa,multiplied,atA⟩ := ecdh_through_multiply v rc ep call machine valid fp cursor
    fieldSelect pointAdd radix loopRows base entry pre start input pointAddr scalar affine grow
  have toA := entry.trans sa
  obtain ⟨k₂,b,ab,atB,inverted⟩ := ecdh_invert_z v rc ep call machine valid fp cursor inverse entry (by omega)
    atA toA pre start multiplied ⟨k₁,sa⟩
  have toB := toA.trans ab
  obtain ⟨k₃,c,bc,atC,selected⟩ := ecdh_select_inverse v rc ep call machine valid fp cursor fieldSelect entry
    (by omega) atB toB pre start inverted
  have toC := toB.trans bc
  obtain ⟨k₄,d',cd,atD,xy⟩ := ecdh_coordinates v rc ep call machine valid fp cursor mul entry
    (by omega) atC toC pre start selected
  have toD := toC.trans cd
  obtain ⟨q,dq,atQ,saved⟩ := ecdh_save_coordinates v rc ep call machine valid fp cursor atD toD pre start xy
  have toQ := toD.trans dq
  obtain ⟨k₅,r,qr,atR,x⟩ := ecdh_select_xy v rc ep call machine valid fp cursor fieldSelect entry
    (by omega) atQ toQ pre start saved
  have toR := toQ.trans qr
  obtain ⟨z,rz,prepared⟩ := Ecdh.Normalize.Finish.Output.prepare_exact pre.toCalleePre x
  have atZ := ecdh_output_arguments v rc ep call machine valid fp cursor atR toR x.rip
    (by rw [x.rsp,start,BitVec.sub_sub]; rfl)
  obtain ⟨k₆,u,zu,result,bytes,after⟩ := ecdh_convert_return v rc ep call machine valid fp cursor fromMont entry
    (by omega) atZ (toR.trans rz) pre start out prepared
  rw [Ecdh.Normalize.Finish.selected_xBytes] at bytes
  have toOutput := (((((sa.trans ab).trans bc).trans cd).trans dq).trans qr).trans rz
  exact ⟨_,u,toOutput.trans zu,
    result,bytes,by simpa only [Nat.add_assoc] using after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
