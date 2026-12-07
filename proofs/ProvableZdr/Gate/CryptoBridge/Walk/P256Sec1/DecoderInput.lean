import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderCall
import ProvableZdr.Gate.CryptoBridge.AesGcm.MappedInput

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Prelude Proof Proof.Crypto Spec Spec.Gate P256.Proofs.Program P256.Spec.Program.Routines
open P256.Proofs.Sec1.Wrapper X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Identify the raw decoder argument with the complete payload observed by PID 1. -/
theorem decoderInput {e : Edge} {initial s input} (v : EntryView e.after initial) (fp : Footprint v .p256)
    (valid : sec1Op.valid initial input) (obs : sec1Op.observed e.after input)
    (entry : DecoderEntry initial s input (returnBoundary initial))
    (source : s.regValue .rsi = memLoad initial.external (initial.regValue .rdi) 64) :
    v.Covers (registerRegion s .rsi input.size) := by
  obtain ⟨slices,call⟩ := valid
  obtain ⟨_,shape,_⟩ := singleton_call_input call
  have tableBound := call.inputsInMemory.pointerTableValid.2
  rw [shape] at tableBound
  have low : reg e.after .rdi + 8 < 2^32 := by
    change (initial.regValue .rdi).toNat + 8 < 2^32 at tableBound
    rw [v.registers] at tableBound
    exact tableBound
  obtain ⟨⟨_,args,_,_⟩,_,_⟩ := obs
  obtain ⟨addr,bound,word,_,payload⟩ := args 0 input rfl
  have wordAtEntry : wordAt e.after (reg e.after .rdi) addr := by simpa using word
  have cover : v.Covers ⟨reg e.after .rdi,8⟩ := by
    simpa only [littleBytes_size] using fp.coversObserved wordAtEntry (by rw [littleBytes_size]; exact low)
  have raw : (Prelude.MemoryRegion.mk (initial.regValue .rdi).toNat 8).Word64At initial.external
      (BitVec.ofNat 64 addr) := by simpa only [reg,v.registers] using v.word wordAtEntry cover
  have ptr := source.trans (word64_memLoad raw)
  have addrNat : (s.regValue .rsi).toNat = addr := by rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  have bounded : addr + input.size < 2^32 := addrNat ▸ entry.pre.inputBounded
  simpa only [registerRegion,addrNat] using fp.coversObserved payload bounded

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
