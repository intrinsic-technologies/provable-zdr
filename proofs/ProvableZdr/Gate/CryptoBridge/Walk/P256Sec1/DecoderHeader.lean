import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Prologues
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderInput
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.LengthCompare
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SetCondition
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DiscardFlags
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import P256.Proofs.Sec1.Decode.Validated
import P256.Proofs.Sec1.Wrapper.DecoderReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- The public decoder's stack and destination fit the caller's original frame. -/
theorem Sec1.decoderInside {e ret initial s input} (v : EntryView e.after initial) (call : CryptoCall .p256 e ret)
    (valid : sec1Op.valid initial input) (entry : DecoderEntry initial s input (returnBoundary initial)) {a}
    (hit : (registerRegion s .rdi 80).Contains a ∨ (Stack.region s 3680).Contains a) : Sec1.inside e a := by
  have sp : stackPtr initial = stackPtr e.after := v.registers .rsp
  have caller : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
  apply Or.inr
  apply Or.inl
  have region {r : MemoryRegion} (hr : r ∈ #v[registerRegion s .rdi 80, Stack.region s 3680]) (mem : r.Contains a) :
      (stackPtr e.after).toNat - 4048 ≤ a ∧ a < (stackPtr e.after).toNat := by
    obtain ⟨lo,hi⟩ := decoder_region_bounds (stackOfValid .sec1 valid) entry hr
    rw [sp] at lo hi
    have ml := mem.1
    have mh := mem.2
    omega
  exact hit.elim (region (by simp)) (region (by simp))

private abbrev decoderTag : ScalarLoad := ⟨0x10e4f7,3,.base 6 .none,8,1⟩

/-- The observed 65-byte input takes both header checks to the encoding
preparation block. The first load uses the observed pointer at the reached CALL. -/
theorem sec1_decoder_header {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = sec1Op.entry) (machine : MachineReady initial)
    (valid : sec1Op.valid initial input) (obs : sec1Op.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ s t, Advances (returnBoundary initial) 21 initial s ∧ DecoderEntry initial s input (returnBoundary initial) ∧
      v.Covers (registerRegion s .rsi input.size) ∧ Advances (returnBoundary initial) 38 initial t ∧
      P256.Proofs.Sec1.Decode.ValidatedEntry s t (returnBoundary initial) input ∧ Sec1At v 38 0x10e522 := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  obtain ⟨s,path,decoder,base,source⟩ := sec1_decoder_call_source v rc ep call entry machine valid obs fp src
  have watch := Sec1.decoderInput v fp valid obs decoder source
  have pre : P256.Proofs.Sec1.DecodePre s (returnBoundary initial) input := ⟨decoder.pre,decoder.inputBytes,decoder.length⟩
  obtain ⟨p5,_⟩ := Sec1.decoderPrologue (w := .sec1) rfl key v rc ep call machine valid fp src path base pre
    (fun _ hit => Sec1.decoderInside v call valid decoder (.inr hit))
  obtain ⟨⟨b,seven,ipB,si,read⟩,⟨u,fifteen,ipU,cx⟩,t,seventeen,stT⟩ :=
    P256.Proofs.Sec1.Decode.uncompressed_header pre obs.2.1 obs.2.2
  have p6 : Sec1At v 27 0x10e4f1 := p5.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p7 := p6.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 4) 6 0x197)
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨b,path.trans seven,ipB⟩
  have addr : decoderTag.addr b = b.regValue .rsi := BitVec.add_zero _
  have p8 := Sec1.load key v rc ep call machine valid fp src decoderTag (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)
    p7 (path.trans seven) (addr ▸ read) (by
      intro j hj
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      rw [addr,si]
      have bound : 0 < input.size := by rw [obs.2.1]; decide
      simpa only [registerRegion,MemoryRegion.start,Nat.add_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq,
        BitVec.ofNat_eq_ofNat,BitVec.add_zero] using watch ⟨0,bound⟩)
  have p9 : Sec1At v 30 0x10e4fe := p8.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p10 : Sec1At v 31 0x10e501 := p9.setConditionByte key v rc ep call machine valid fp src
    (cc := 2) (dst := 0) rfl rfl rfl rfl (by decide) rfl
  have p11 : Sec1At v 32 0x10e504 := p10.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p12 : Sec1At v 33 0x10e507 (fun _ => False) := p11.discardFlags key v rc ep call machine valid fp src
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
  have p13 : Sec1At v 34 0x10e50a := p12.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p14 : Sec1At v 35 0x10e50e := p13.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have toU := path.trans fifteen
  have p15 := p14.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 6 0x17a)
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨u,toU,ipU⟩
  have p16 := Sec1.compareLength v rc ep call machine valid fp src p15 toU cx
  have toT := path.trans seventeen
  exact ⟨s,t,path,decoder,watch,toT,stT,p16.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 6 0x16c)
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨t,toT,stT.rip⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
