import P256.Proofs.EcdhWrapper.Peer.Return
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Buffered
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.PeerCall

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- Use the SEC1 result at the actual machine return and retain the wrapper's scalar and saved words. -/
theorem ecdh_decoded_peer {h e ret state initial args f g n m tick s addr live}
    (affineRows : UncompressedAffineRows) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (obs : ecdhOp.observed e.after args)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106b70 live) (path : Advances (returnBoundary initial) tick initial s)
    (entry : Peer.InputFrame initial s args.1 args.2 addr 0x106b70)
    (encoded : P256.Proofs.Sec1.EncodedPointAt s (stackPtr initial-264) args.2) :
    ∃ point j t, Points.decodePoint args.2 = some point ∧ Advances (returnBoundary initial) j s t ∧
      Peer.InputFrame initial t args.1 args.2 addr 0x106b85 ∧ P256.Proofs.Sec1.AffineAt t (stackPtr initial-128) point ∧
      t.external[stackPtr initial-56]? = some 1 ∧ EcdhAt v (tick+j) 0x106b85 (fun _ => False) := by
  obtain ⟨hb,hm,df,loaded,grow,rip,rsp,input,len,ptr,scalar,frame,saved,ra,out,cap,mx,fc⟩ := entry
  have raw := valid.choose_spec
  obtain ⟨c,k,t,three,run,result,value,spC,outC,ag,atT⟩ := ecdh_peer_decode affineRows v rc ep call machine valid obs fp src
    base path hb hm df loaded grow rip rsp encoded
  obtain ⟨point,_,_,_,decoded,_,_⟩ := arguments_decoded raw.argumentsValid
  rw [decoded] at value
  have word (j : Nat) (range : j≤48 ∨ j=464 ∨ j=472) := Peer.return_word raw.stackAvailable.1 ag spC outC result range
  obtain ⟨c',step,_,_,_,_,retC,_⟩ := Peer.enter_exact raw hb hm df loaded grow
    (outer_boundary raw machine.2 machine.1) rip rsp encoded
  cases Option.some.inj (three.symm.trans step)
  have tag : stackPtr initial-128+72 = stackPtr initial-56 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  refine ⟨point,3+k,t,decoded,three.trans run,?_,value.1,by simpa only [tag] using value.2,?_⟩
  · refine ⟨result.bindingsSupported,result.machine,result.directionFlag,result.loaded,
      fun x hx => result.allocated x (ag.grow x (grow x hx)),result.rip.trans retC,?_,
      (result.calleeSaved .r12 (by simp)).trans ((ag.read (n := 64) (r := 12) (by simp [Peer.callComponents])).trans input),
      (result.calleeSaved .rbp (by simp)).trans ((ag.read (n := 64) (r := 5) (by simp [Peer.callComponents])).trans len),
      ptr,Peer.return_scalar raw.stackAvailable.1 ag spC outC result scalar,
      Peer.return_frame raw.stackAvailable.1 frame ag spC outC result,?_,?_,
      (word 472 (.inr (.inr rfl))).trans out,(word 464 (.inr (.inl rfl))).trans cap,
      result.mxcsr.trans ((ag.mxcsr (by simp [Peer.callComponents])).trans mx),
      result.fp87.trans ((ag.fcw (by simp [Peer.callComponents])).trans fc)⟩
    · have back : stackPtr t = stackPtr c+8 := result.rsp
      rw [back,spC]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      rfl
    · intro reg member
      have bound : reg.2 ≤ 48 := by
        simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (word reg.2 (.inl bound)).trans (saved reg member)
    · have keep := word 0 (.inl (by decide))
      simp only [BitVec.sub_zero] at keep
      exact keep.trans ra
  · simpa only [Nat.add_assoc] using atT

end ProvableZdr.Gate.CryptoBridge.P256Body
