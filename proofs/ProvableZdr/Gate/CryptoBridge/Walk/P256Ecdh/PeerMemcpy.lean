import P256.Proofs.EcdhWrapper.Peer.Pad.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.MemoryCalls
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Memcpy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- Copy all 65 uncompressed peer bytes from the observed input slice to the
wrapper's affine buffer, with the same final state for the raw and paired runs. -/
theorem ecdh_peer_memcpy {h e ret state initial args f g n m tick s address live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (obs : ecdhOp.observed e.after args)
    (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106a29 live) (path : Advances (returnBoundary initial) (tick+3) initial s)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (hb : MachineRamUnitStrideDecodable bodyBindings s) (hm : SupportedIntegerMachineState bodyBindings.processor s)
    (direction : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP = 0x106a37) (rsp : stackPtr s = stackPtr initial-504)
    (dst : s.regValue .rdi = stackPtr initial-336) (source : s.regValue .rsi = address)
    (count : s.regValue .rdx = BitVec.ofNat 64 args.2.size)
    (pointer : memLoad initial.external (initial.regValue .rdi+8) 64 = address)
    (bound : (MemoryRegion.mk address.toNat args.2.size).Bounded)
    (bytes : (MemoryRegion.mk address.toNat args.2.size).HasBytes s.external args.2) :
    ∃ fuel c t, Advances (returnBoundary initial) 1 s c ∧ Advances (returnBoundary initial) fuel c t ∧
      (callEffect (fun _ => Peer.Pad.memoryTarget true) (Peer.Pad.memoryReturn true) s).Holds s c ∧
      c.regValue .rdi = stackPtr initial-336 ∧ CalleeResult c t (returnBoundary initial) args.2.size 0 ∧
      P256.Proofs.Sec1.EncodedPointAt t (stackPtr initial-336) args.2 ∧
      EcdhAt v (tick+4+fuel) 0x106a3d (fun _ => False) := by
  obtain ⟨_,_,_,_,_,_,shape⟩ := arguments_decoded valid.choose_spec.argumentsValid
  obtain ⟨size,_⟩ := ecdhUncompressed obs
  obtain ⟨c,one,effect,pre,sp,out,input,data,len⟩ := Peer.Pad.copy_entry valid.choose_spec
    outside hb hm direction loaded grow rip rsp shape dst source count pointer bound bytes
  have entered := ecdh_peer_memcpy_entry v rc ep call machine valid fp src base path rip rsp
  have reads := (ecdh_input_reads v fp valid obs 1 args.2 rfl).2.2.2
  obtain ⟨fuel,t,run,result,values,_,after⟩ := ecdh_memcpy v rc ep call machine valid fp src entered
    (path.trans one) pre len (by omega) (depth := 504) sp (by decide) (by
      intro j hj
      rw [input,← pointer]
      exact reads j hj) (by
      intro j hj
      rw [out]
      exact stackBytesInsideEntry (im := .p256) .ecdh v (stackOfValid .ecdh valid) (offset := 336) (bytes := args.2.size)
        (by decide) (by omega) ⟨j,hj,rfl⟩)
  have retPC : (returnBoundary c).rip = 0x106a3d := (callEffect_stack effect).1
  refine ⟨fuel,c,t,one,run,effect,out,result,⟨shape,?_⟩,retPC ▸ after⟩
  intro i hi
  have inside : i < args.2.size := by omega
  have byte := data.2 ⟨i,inside⟩
  simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at byte
  have copied := values i inside
  rw [out,input] at copied
  change t.external[stackPtr initial-336#64+BitVec.ofNat 64 i]?=_
  rw [copied,byte]
  simp only [Array.getElem?_eq_getElem (show i<args.2.data.size from inside),Option.getD_some,
    ByteArray.getElem_eq_getElem_data]

end ProvableZdr.Gate.CryptoBridge.P256Body
