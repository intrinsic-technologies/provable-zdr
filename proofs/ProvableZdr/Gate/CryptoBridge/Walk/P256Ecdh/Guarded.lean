import P256.Proofs.EcdhWrapper.Peer.Guarded
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.PeerGuards
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ScalarPayload

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- Advance from the initialized wrapper through scalar validation and the peer's tag-indexed length guard. -/
theorem ecdh_guarded_peer {h e ret state initial args f g n m}
    (decodeRows : EcdhScalarRows) (selectRows : EcdhScalarSelectRows) (eqRows : EcdhScalarZeroRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entryPC : e.after.RIP.toNat = ecdhOp.entry) (obs : ecdhOp.observed e.after args) :
    ∃ tick address t, Advances (returnBoundary initial) tick initial t ∧
      Peer.InputFrame initial t args.1 args.2 address 0x106a04 ∧ EcdhAt v tick 0x106a04 := by
  obtain ⟨k,a,path,start,atA⟩ := ecdh_scalar_prefix decodeRows selectRows eqRows v rc ep call machine valid fp src entryPC obs
  obtain ⟨b,ab,readyB,loadedB,ripB,rspB,scalarB,frameB,agB,atB⟩ :=
    ecdh_scalar_payload v rc ep call machine valid fp src atA path start
  have pointersB : b.regValue .r12 = initial.regValue .rdi :=
    (agB.read (n := 64) (r := 12)
      (by simp [Scalar.payloadClobbers,Nonzero.clobbers])).trans start.pointers
  have countB : b.regValue .r13 = 2 :=
    (agB.read (n := 64) (r := 13)
      (by simp [Scalar.payloadClobbers,Nonzero.clobbers])).trans start.count
  have lengthsB : b.regValue .r15 = initial.regValue .rdx :=
    (agB.read (n := 64) (r := 15)
      (by simp [Scalar.payloadClobbers,Nonzero.clobbers])).trans start.lengths
  obtain ⟨address,t,bt,readyT,loadedT,ripT,source,length,pointer,_,_,_,memory,frame,agT,atT⟩ :=
    ecdh_peer_guards v rc ep call machine valid fp src obs atB (path.trans ab) readyB loadedB frameB ripB rspB
      countB pointersB lengthsB
  exact ⟨_,address,t,(path.trans ab).trans bt,
    Peer.guarded_facts valid.choose_spec start readyB rspB scalarB agB readyT loadedT ripT source length pointer
      memory frame agT,atT⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
