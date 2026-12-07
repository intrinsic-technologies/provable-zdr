import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.WrapperEntry
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Finish

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- Consume the actual return state of the DH routine, copy its x-coordinate to the
caller, scrub the temporary words, and return to the original caller. -/
theorem ecdh_wrapper_return {h e ret state initial args f g n m tick s c u k addr point live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s) (frame : Peer.InputFrame initial s args.1 args.2 addr 0x106bc5)
    (decoded : Points.decodePoint args.2 = some point) (three : Advances (returnBoundary initial) 3 s c)
    (entered : Multiply.Entered initial s c (Arith.uint args.1) point)
    (step : Advances (returnBoundary initial) k c u) (result : CalleeResult c u (returnBoundary initial) 32 3464)
    (bytes : (registerRegion c .rdi 32).HasBytes u.external
      (Points.xBytes (P256.Proofs.Projective.Multiply.model (P256.Proofs.ProjectiveWrapper.Decode.projective point) (Arith.uint args.1)).toAffine))
    (atU : EcdhAt v (tick+3+k) 0x106bd5 live) : EcdhReturned v (tick+3+k+61) := by
  obtain ⟨_,_,_,_,grow,_,_,_,_,_,_,frameS,saved,ra,out,cap,_⟩ := frame
  have raw := valid.choose_spec
  have work : MemoryWriteFrame s u #v[Multiply.work initial] := memoryWriteFrame_trans entered.frame
    (result.stack_frame raw.stackAvailable.1 entered.rsp entered.output (by decide) (by decide) (by decide) (by decide))
  have word (j : Nat) (bound : j≤472) := Multiply.upper_read (n := 64) raw.stackAvailable.1 work bound (by omega)
  have size : args.1.size = 32 := ((arguments_iff args.1 args.2).mp raw.argumentsValid).1
  rw [machine_output_of_decoded size decoded] at bytes
  apply ecdh_finish v rc ep call machine valid fp src atU ((path.trans three).trans step)
    result.bindingsSupported result.machine result.directionFlag result.loaded
    (fun x hx => result.allocated x (entered.agrees.grow x (grow x hx))) (result.rip.trans entered.ret)
  · have sp : stackPtr u = stackPtr c+8 := result.rsp
    rw [sp,entered.rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · simpa only [registerRegion,entered.output] using bytes
  · exact memoryWriteFrame_trans frameS (Multiply.wrapper_memory raw work)
  · intro reg member
    have bound : reg.2 ≤ 472 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (word reg.2 bound).trans (saved reg member)
  · have keep := word 0 (by decide)
    simp only [BitVec.sub_zero] at keep
    exact keep.trans ra
  · exact (word 472 (by decide)).trans out
  · exact (word 464 (by decide)).trans cap

end ProvableZdr.Gate.CryptoBridge.P256Body
