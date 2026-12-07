import P256.Proofs.EcdhWrapper.Peer.Pad.Returned
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Guarded
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.EmptyFill
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.PeerMemcpy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
open Peer.Pad
attribute [local instance] bodyBindings

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (obs : ecdhOp.observed e.after args)
  (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid obs fp src in
/-- The uncompressed input still executes the whole padding call, including the three empty REP instructions. -/
theorem ecdh_prepare_peer {tick s address live} (base : EcdhAt v tick 0x106a04 live)
    (path : Advances (returnBoundary initial) tick initial s) (entry : Peer.InputFrame initial s args.1 args.2 address 0x106a04) :
    ∃ u, Advances (returnBoundary initial) 30 s u ∧ Peer.InputFrame initial u args.1 args.2 address 0x106a29 ∧
      EcdhAt v (tick+30) 0x106a29 (fun _ => False) := by
  have facts := entry
  obtain ⟨hb,hm,dir,loaded,grow,rip,rsp,_,length,_⟩ := facts
  obtain ⟨size,_⟩ := ecdhUncompressed obs
  have outside := outer_boundary valid.choose_spec machine.2 machine.1
  obtain ⟨a,eight,ready,_,ea,_⟩ := setup_checked (returnBoundary initial) outside args.2.size (.inr (.inr size)) _
    (_root_.Crypto.BlockRow.ignore setupRows).checked s (readyToStep hm hb)
    (programText_slice (programLoaded_codeIn loaded) 0x6a04 setupBytes (by decide) (by decide +kernel)) ⟨rip,length⟩
  have ag : AgreesExcept [.reg 0,.reg 2,.reg 7,.reg 6,.flags,.rip] s a := by
    simpa [setupEffect,Effect.components,Write.component,Operand.component] using ea.agrees
  have ext := ag.external (by simp [Component.Covers])
  have spA : stackPtr a = stackPtr initial-504 := (ag.read (n := 64) (r := 4) (by simp)).trans rsp
  have dst : a.regValue .rdi = stackPtr initial-336#64+BitVec.ofNat 64 args.2.size := by
    have w : a.regValue .rdi = stackPtr s+BitVec.ofNat 64 args.2.size+168 := ea.writes.2.2.1
    rw [w,rsp,size]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  obtain ⟨c,one,effect,pre,sp,out,zero,len⟩ := fill_entry valid.choose_spec outside
    (bindingsSupported_of_ready_agrees hb ready ag) (supportedMachine_of_ready_agrees hm ready ag)
    (ag.directionFlagClear (by simp) dir) (by simpa only [ProgramLoaded,ext] using loaded)
    (fun x hx => ag.grow x (grow x hx)) ea.rip spA (by omega) dst ea.writes.2.2.2 ea.writes.2.1
  have toA := path.trans eight
  have atC := ecdh_padding_entry v rc ep call machine valid fp src base toA ea.rip spA
  have count : 65-args.2.size = 0 := by omega
  rw [count] at pre len
  obtain ⟨u,finish,result,_,atU⟩ := ecdh_empty_fill v rc ep call machine valid fp src atC (toA.trans one) pre
    (by rw [zero]; rfl) len sp (callEffect_stack effect).1
  exact ⟨u,(eight.trans one).trans finish,returned valid.choose_spec entry ag effect out
    (by omega) (by omega) result,atU⟩

include v rc ep call machine valid obs fp src in
/-- Execute the indirect memcpy and retain the complete saved frame together with the peer bytes. -/
theorem ecdh_padded_peer {tick s address live} (base : EcdhAt v tick 0x106a29 live)
    (path : Advances (returnBoundary initial) tick initial s) (entry : Peer.InputFrame initial s args.1 args.2 address 0x106a29) :
    ∃ k t, Advances (returnBoundary initial) k s t ∧ Peer.InputFrame initial t args.1 args.2 address 0x106a3d ∧
      P256.Proofs.Sec1.EncodedPointAt t (stackPtr initial-336) args.2 ∧ EcdhAt v (tick+k) 0x106a3d (fun _ => False) := by
  have facts := entry
  obtain ⟨hb,hm,dir,loaded,grow,rip,rsp,srcReg,length,pointer,_,frame,_⟩ := facts
  obtain ⟨size,_⟩ := ecdhUncompressed obs
  have outside := outer_boundary valid.choose_spec machine.2 machine.1
  obtain ⟨a,three,ready,_,ea,_⟩ := copy_setup_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore copySetupRows).checked s (readyToStep hm hb)
    (programText_slice (programLoaded_codeIn loaded) 0x6a29 copySetupBytes (by decide) (by decide +kernel)) rip
  have ag : AgreesExcept [.reg 7,.reg 6,.reg 2,.rip] s a := by
    simpa [copySetupEffect,Effect.components,Write.component,Operand.component] using ea.agrees
  have ext := ag.external (by simp [Component.Covers])
  have spA : stackPtr a = stackPtr initial-504 := (ag.read (n := 64) (r := 4) (by simp)).trans rsp
  have dst : a.regValue .rdi = stackPtr initial-336#64 := by
    have w : a.regValue .rdi = stackPtr s+168 := ea.writes.1
    rw [w,rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  obtain ⟨addr,old,_,bound,bytes,_⟩ := Peer.Guards.preserved_peer valid.choose_spec frame
  have eq := old.symm.trans pointer
  rw [eq] at bound bytes
  obtain ⟨n,c,t,one,finish,effect,out,result,encoded,atT⟩ := ecdh_peer_memcpy v rc ep call machine valid obs fp src
    base (path.trans three) outside (bindingsSupported_of_ready_agrees hb ready ag)
    (supportedMachine_of_ready_agrees hm ready ag) (ag.directionFlagClear (by simp) dir)
    (by simpa only [ProgramLoaded,ext] using loaded) (fun x hx => ag.grow x (grow x hx)) ea.rip spA dst
    (ea.writes.2.1.trans srcReg) (ea.writes.2.2.trans length) pointer bound (by simpa only [ext] using bytes)
  refine ⟨4+n,t,(three.trans one).trans finish,returned valid.choose_spec entry (ag.mono (by simp)) effect
    (offset := 336) out (by omega) (by decide) result,encoded,?_⟩
  simpa only [Nat.add_assoc] using atT

end
end ProvableZdr.Gate.CryptoBridge.P256Body
