import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Tag
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Serialized
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.TailReturn
import P256.Proofs.Sec1.Wrapper.Accepted

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- Join the successful decoder return to the original wrapper RET. -/
theorem sec1_accept {h e ret state initial input f g n m tick s t x y} (serializer : SerializerRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (decoder : DecoderEntry initial s input (returnBoundary initial))
    (result : CalleeResult s t (returnBoundary initial) 80 3680) (path : Advances (returnBoundary initial) tick initial t)
    (base : Sec1At v tick (returnBoundary s).rip (fun _ => False))
    (model : P256.Spec.Points.decodePublicKey input = some (.affine x y))
    (decoded : P256.Proofs.Sec1.PublicKeyResultAt t (s.regValue .rdi) (some (.affine x y))) :
    ∃ fuel, Sec1Returned v fuel := by
  have stack := stackOfValid .sec1 valid
  have st := decoder_return_state stack decoder result
  have ip := result.rip.trans decoder.decoderReturn
  have tag := decoded.1
  rw [decoder.destination] at tag
  rw [decoder.decoderReturn] at base
  obtain ⟨a,toA,stA,ipA,atA⟩ := sec1_tag_branch (flag := true) v rc ep call machine valid fp src base path st tag ip
  obtain ⟨a',three,_,_,_,ag⟩ := tag_branch (valid := true) st stack decoder.pre.outerBoundary ip tag
  have eq := RunResult.outOfFuel.inj (Option.some.inj (toA.symm.trans (path.trans three)))
  subst a'
  have affine : P256.Proofs.Sec1.AffineAt a (stackPtr initial - 224) (.affine x y) := by
    apply decoded.2.of_bytes_eq
    intro i hi
    rw [ag.external (by simp [Component.Covers]),decoder.destination]
    congr 2
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  obtain ⟨j,b,toB,stB,atB,ipB,bytes,rbx,r14⟩ := sec1_serialized serializer v rc ep call machine valid fp src atA toA stA ipA affine
  exact sec1_tail_return v rc ep call machine valid fp src atB toB stB model ipB
    (rbx.trans ((ag.read (n := 64) (r := 3) (by simp)).trans ((result.calleeSaved .rbx (by simp)).trans decoder.output)))
    (r14.trans ((ag.read (n := 64) (r := 14) (by simp)).trans ((result.calleeSaved .r14 (by simp)).trans decoder.capacity))) bytes

end ProvableZdr.Gate.CryptoBridge.P256Body
