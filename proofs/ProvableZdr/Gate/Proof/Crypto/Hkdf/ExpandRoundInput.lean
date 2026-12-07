import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Footprint
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandRoundPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandInputs
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCounter

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The selected HMAC context and the loop locals that the output-copy code consumes. -/
structure DigestEntry (entry s t : RamState) (boundary : ReturnBoundary) (key info : ByteArray) (length : Nat) : Prop where
  saved : SavedFrame entry t boundary length
  pc : t.RIP = 0x2000f95a
  hmac : HmacAt t (stackPtr t+80) key (((blocks .sha256 key info 0).2 ++ info) ++ ⟨#[1]⟩)
  memcpy : t.regValue .r12 = 0x2000dd60
  counter : slot t 256 = 0
  remaining : slot t 8 = BitVec.ofNat 64 (length-32)
  destination : slot t 432 = entry.regValue .rcx
  size : slot t 264 = BitVec.ofNat 64 (min length 32)
  «slots» : ∀ i ∈ ([232,240,248,416,424,440] : List (BitVec 64)), slot t i = slot s i
  frame : MemoryWriteFrame s t #v[Stack.region entry 2264]

/-- Start the single output round, consume all input slices and append its RFC 5869 counter. -/
theorem digestEntry {e : Edge} {h ret state initial args c s tick} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (core : ExpandFromPrk.ReadyBody initial c args.prk)
    (p : Vector (BitVec 64) 5) :
    let inputs := expandInputs p args.suite args.label args.info args.length
    ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial args.prk inputs args.length →
    ArrayPre c (returnBoundary initial) args.prk inputs args.length →
    LoopState c s (returnBoundary initial) args.prk (concatenation inputs) args.length 0 →
    0 < args.length → args.length ≤ 32 → Covered v tick s →
    ∃ j t, DigestEntry c s t (returnBoundary initial) args.prk (concatenation inputs) args.length ∧ Covered v j t := by
  intro inputs valid pre head positive size paired
  have bound : args.length ≤ 8160 := by omega
  obtain ⟨a,traced,svA,ipA,hmacA,copyA,destA,remA,chunkA,slotsA,frameA⟩ :=
    startInfoObserved pre.toBodyPre head positive bound
  have sp : stackPtr s = stackPtr initial-920 := by
    rw [show stackPtr s = stackPtr c-536 from head.sp,core.rsp,BitVec.sub_sub]; rfl
  have pc : s.RIP = 0x2000f586 := by simpa only [Nat.mul_zero,if_pos positive] using head.pc
  have atA := roundPrefix v facts paired sp pc core.context (traced rfl)
  obtain ⟨_,b,_,svB,ipB,hmacB,copyB,destB,writesB,j,atB⟩ :=
    absorbInputs v facts core p valid pre positive bound svA ipA atA
      ((slotsA 248 (by decide)).trans head.count) ((slotsA 232 (by decide)).trans head.descriptors)
      (by
        have shift : c.regValue .rdx <<< 4 = BitVec.ofNat 64 (16*inputs.size) := by
          rw [← pre.count,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,← BitVec.twoPow_mul_eq_shiftLeft]; rfl
        simpa only [shift] using (slotsA 440 (by decide)).trans head.tableEnd)
      copyA hmacA
  obtain ⟨frameB,slotsB⟩ := infoFrame pre.call.stack svA svB writesB
  have countB := (slotsB 256 (by decide)).trans ((slotsA 256 (by decide)).trans head.counter)
  have chunkB := (slotsB 264 (by decide)).trans chunkA
  have remB := (slotsB 8 (by decide)).trans remA
  obtain ⟨t,cs,k,atT⟩ := Counter.appendWith (n := 0) (counterReplay v facts core.rsp) ⟨j,atB⟩
    pre.toBodyPre positive bound svB ipB countB (by decide) (copyB.trans copyA)
    (show HmacAt b (Counter.base c+272) _ _ by rwa [← (show stackPtr b = Counter.base c from svB.sp)])
  obtain ⟨frameC,slotsC⟩ := counterFrame pre.call.stack svB cs.toSavedFrame cs.frameLocal
  have hash := cs.hmac
  rw [← (show stackPtr t = Counter.base c from cs.sp)] at hash
  refine ⟨k,t,⟨cs.toSavedFrame,cs.pc,hash,cs.memcpy,(slotsC 256 (by decide)).trans countB,?_,?_,?_,?_,
    memoryWriteFrame_trans frameA (memoryWriteFrame_trans frameB frameC)⟩,atT⟩
  · change slot b 8 = BitVec.ofNat 64 args.length at remB
    change slot b 264 = BitVec.ofNat 64 (min args.length 32) at chunkB
    rw [cs.remaining,remB,chunkB,Nat.min_eq_left size,BitVec.sub_self,Nat.sub_eq_zero_of_le size]
  · simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
      (slotsC 432 (by decide)).trans (destB.trans destA)
  · exact (slotsC 264 (by decide)).trans chunkB
  · intro i mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact (slotsC _ (by decide)).trans ((slotsB _ (by decide)).trans (slotsA _ (by decide)))

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
