import P256.Proofs.EcdhWrapper.Computed
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Decoded
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.PeerTransfer
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhEntry

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- The wrapper has pushed the inner ECDH return word. Its caller's frame and the
raw DH precondition belong to the same execution that reached this measured row. -/
theorem ecdh_wrapper_entry {h e ret state initial args f g n m}
    (decodeRows : EcdhScalarRows) (selectRows : EcdhScalarSelectRows) (eqRows : EcdhScalarZeroRows)
    (affineRows : UncompressedAffineRows) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (obs : ecdhOp.observed e.after args)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entryPC : e.after.RIP.toNat = ecdhOp.entry) :
    ∃ tick addr point u c, Points.decodePoint args.2 = some point ∧ Advances (returnBoundary initial) tick initial u ∧
      Peer.InputFrame initial u args.1 args.2 addr 0x106bc5 ∧ Advances (returnBoundary initial) 3 u c ∧
      Multiply.Entered initial u c (Arith.uint args.1) point ∧ EcdhAt v (tick+3) 0x100000 := by
  obtain ⟨j,addr,b,toB,fb,encoded,atB⟩ := ecdh_buffered_peer decodeRows selectRows eqRows v rc ep call machine valid obs fp src entryPC
  obtain ⟨point,k,s,decoded,bs,fs,affine,tag,atS⟩ := ecdh_decoded_peer affineRows v rc ep call machine valid obs fp src atB toB fb encoded
  obtain ⟨hb,hm,df,loaded,grow,rip,rsp,input,len,ptr,scalar,frame,saved,ra,out,cap,mx,fc⟩ := fs
  have raw := valid.choose_spec
  have path := toB.trans bs
  have atU := ecdh_peer_transfer v rc ep call machine valid fp src atS path hb hm df loaded grow rip rsp tag
  obtain ⟨u,su,iu,spu,rdx,affineU,hu,mu,du,lu,gu,regs,xu,fu,_,frameU,_,ag⟩ :=
    Peer.Result.correct_exact machine.1 machine.2 raw hb hm df loaded grow frame rip rsp affine tag
  have scalarU := Peer.scalar_after_padding raw.stackAvailable.1 (Peer.Result.work_frame raw.stackAvailable.1 ag) scalar
  obtain ⟨c,three,entered,atC⟩ := ecdh_dh_entry v rc ep call machine valid fp src atU (path.trans su)
    hu mu du lu gu iu spu rdx scalarU affineU
  refine ⟨_,addr,point,u,c,decoded,path.trans su,?_,three,entered,atC⟩
  have word (j : Nat) (range : j≤48 ∨ j=464 ∨ j=472) := peer_result_word raw.stackAvailable.1 ag range
  refine ⟨hu,mu,du,lu,gu,iu,spu,(regs .r12 (by simp)).trans input,(regs .rbp (by simp)).trans len,ptr,scalarU,
    frameU,?_,?_,(word 472 (.inr (.inr rfl))).trans out,(word 464 (.inr (.inl rfl))).trans cap,xu.trans mx,fu.trans fc⟩
  · intro reg member
    have bound : reg.2 ≤ 48 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (word reg.2 (.inl bound)).trans (saved reg member)
  · have keep := word 0 (.inl (by decide))
    simp only [BitVec.sub_zero] at keep
    exact keep.trans ra

end ProvableZdr.Gate.CryptoBridge.P256Body
