import P256.Proofs.EcdhWrapper.Peer.Buffered
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Padding

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- Present the actual 65-byte peer buffer to the SEC1 decoder after all 45 stack transfers. -/
theorem ecdh_buffered_peer {h e ret state initial args f g n m}
    (decodeRows : EcdhScalarRows) (selectRows : EcdhScalarSelectRows) (eqRows : EcdhScalarZeroRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (obs : ecdhOp.observed e.after args)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entryPC : e.after.RIP.toNat = ecdhOp.entry) :
    ∃ tick addr t, Advances (returnBoundary initial) tick initial t ∧ Peer.InputFrame initial t args.1 args.2 addr 0x106b70 ∧
      P256.Proofs.Sec1.EncodedPointAt t (stackPtr initial-264) args.2 ∧ EcdhAt v tick 0x106b70 (fun _ => False) := by
  obtain ⟨k,addr,a,toA,frameA,atA⟩ := ecdh_guarded_peer decodeRows selectRows eqRows v rc ep call machine valid fp src entryPC obs
  obtain ⟨b,ab,frameB,atB⟩ := ecdh_prepare_peer v rc ep call machine valid obs fp src atA toA frameA
  obtain ⟨l,s,bs,frameS,bytes,atS⟩ := ecdh_padded_peer v rc ep call machine valid obs fp src atB (toA.trans ab) frameB
  obtain ⟨hs,ms,ds,ls,gs,ips,sps,input,len,ptr,scalar,frame,saved,ra,out,cap,mx,fc⟩ := frameS
  have path := (toA.trans ab).trans bs
  have atT := ecdh_buffer_peer v rc ep call machine valid fp src atS path ips sps
  have raw := valid.choose_spec
  obtain ⟨t,step,readyT,loadedT,ripT,rspT,encoded,regs,words,ag⟩ := Peer.Buffer.correct raw
    (outer_boundary raw machine.2 machine.1) (readyToStep ms hs) ls gs sps ips bytes
  refine ⟨_,addr,t,path.trans step,?_,encoded,atT⟩
  refine ⟨bindingsSupported_of_ready_agrees hs readyT ag,supportedMachine_of_ready_agrees ms readyT ag,
    ag.directionFlagClear (by simp [Peer.Buffer.components]) ds,loadedT,fun x hx => ag.grow x (gs x hx),
    ripT,rspT,(regs .r12 (by simp)).trans input,(regs .rbp (by simp)).trans len,ptr,Peer.buffer_scalar sps ag scalar,
    memoryWriteFrame_trans frame (Peer.buffer_frame raw sps ag),?_,?_,
    (words 472 (.inr (by decide))).trans out,(words 464 (.inr (by decide))).trans cap,
    (ag.mxcsr (by simp [Peer.Buffer.components])).trans mx,(ag.fcw (by simp [Peer.Buffer.components])).trans fc⟩
  · intro reg member
    have bound : reg.2 ≤ 48 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (words reg.2 (.inl bound)).trans (saved reg member)
  · have keep := words 0 (.inl (by decide))
    simp only [BitVec.sub_zero] at keep
    exact keep.trans ra

end ProvableZdr.Gate.CryptoBridge.P256Body
