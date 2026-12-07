import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderHeader
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderMemoryCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderSetup
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Memset
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Memcpy
import P256.Proofs.Sec1.Decode.Prepare.Prefix

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Decode
open P256.Proofs.Sec1.Decode.Prepare P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- Establish the 65-byte stack buffer through the actual calls to memset and
memcpy, including both nested returns. The copy reads the observed source. -/
theorem sec1_decoder_buffer {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = sec1Op.entry) (machine : MachineReady initial)
    (valid : sec1Op.valid initial input) (obs : sec1Op.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ s j t, Advances (returnBoundary initial) 21 initial s ∧ 21 ≤ j ∧
      DecoderEntry initial s input (returnBoundary initial) ∧ Advances (returnBoundary initial) j initial t ∧
      (∃ fuel, Advances (returnBoundary initial) fuel s t) ∧ BufferReady s t input ∧ Sec1At v j 0x10e561 := by
  obtain ⟨s,t,toS,decoder,watch,toT,header,base⟩ := sec1_decoder_header v rc ep call entry machine valid obs fp src
  have size := obs.2.1
  have pre : DecodePre s (returnBoundary initial) input := ⟨decoder.pre,decoder.inputBytes,decoder.length⟩
  obtain ⟨a,twelve,frA,ipA,dstA,zeroA,lenA,r15,r12,bx,r14⟩ := fill_arguments pre header.toFrame header.rip
    header.output header.source header.length header.shape
  have toA := toT.trans twelve
  have p50 := Sec1.decoderSetup v rc ep call machine valid fp src base
  obtain ⟨b,one,eff,child,spB,dstB,zeroB,lenB⟩ := fill_entry pre frA header.shape ipA dstA zeroA lenA
  have p51 := Sec1.decoderMemoryCall v rc ep call machine valid fp src false p50 toA decoder frA
  have noPad : 65-input.size = 0 := by rw [size]
  have emptyPre : CalleePre b (returnBoundary initial) 0x11c810 0 0 0 := noPad ▸ child
  have boundsB : stackPtr b = stackPtr initial - BitVec.ofNat 64 (552+8) := by rw [spB,decoder.rsp,BitVec.sub_sub]; rfl
  obtain ⟨c,twentyOne,empty,afterFill⟩ := Sec1.memsetEmpty v rc ep call machine valid fp src (toA.trans one) p51
    emptyPre (by rw [zeroB]; rfl) (by rw [lenB,noPad]; rfl) boundsB (by decide)
  have full : CalleeResult b c (returnBoundary initial) (65-input.size) 0 := by rw [noPad]; exact empty
  have frC := after_callee pre frA eff full (result_memory pre frA eff dstB (by omega) (by omega) full)
  have retB : (returnBoundary b).rip = 0x10e552 := (callEffect_stack eff).1
  have saved := memory_callee_saved eff full
  obtain ⟨d,three,frD,ipD,dstD,siD,lenD,outD,zeroD,padD⟩ :=
    copy_arguments pre frC (full.rip.trans retB) ((saved .r15 (by simp)).trans r15) ((saved .r12 (by simp)).trans r12)
      ((saved .rbx (by simp)).trans bx) ((saved .r14 (by simp)).trans r14) (fun _ hi h => False.elim (by omega))
  rw [retB] at afterFill
  have p75 := Sec1.decoderCopySetup v rc ep call machine valid fp src afterFill
  have toD := ((toA.trans one).trans twentyOne).trans three
  obtain ⟨g,step,copyEff,copyPre,spG,dstG,siG,lenG⟩ := copy_entry pre frD header.shape ipD dstD siD lenD
  have p76 := Sec1.decoderMemoryCall v rc ep call machine valid fp src true p75 toD decoder frD
  have boundsG : stackPtr g = stackPtr initial - BitVec.ofNat 64 (552+8) := by rw [spG,decoder.rsp,BitVec.sub_sub]; rfl
  have reads (i : Nat) (hi : i < input.size) : v.watch (g.regValue .rsi + BitVec.ofNat 64 i) := by
    rw [siG]
    simpa only [registerRegion,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using watch ⟨i,hi⟩
  have writes (i : Nat) (hi : i < input.size) : Sec1.inside e (g.regValue .rdi + BitVec.ofNat 64 i).toNat := by
    rw [dstG,decoder.rsp,BitVec.sub_sub]
    apply stackBytesInsideEntry (im := .p256) .sec1 v (stackOfValid .sec1 valid) (offset := 552) (bytes := 65) (by decide) (by decide)
    exact ⟨i,by omega,rfl⟩
  obtain ⟨u,ran,result,afterCopy,stored,_⟩ := Sec1.memcpy v rc ep call machine valid fp src p76 (toD.trans step)
    copyPre lenG (by omega) boundsG (by decide) reads writes
  have retG : (returnBoundary g).rip = 0x10e561 := (callEffect_stack copyEff).1
  rw [retG] at afterCopy
  obtain ⟨head,first⟩ := header.execution
  have localPath := (((((first.trans twelve).trans one).trans twentyOne).trans three).trans step).trans ran
  let head := memcpyHead g input.size
  let count := CopySchedule.retTick head ((input.size-head)/8) ((input.size-head)%8) + 1
  exact ⟨s,76+count,u,toS,by omega,decoder,(toD.trans step).trans ran,⟨_,localPath⟩,
    copy_result pre frD header.shape copyEff spG dstG siG outD zeroD padD result stored,afterCopy⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
