import ProvableZdr.Gate.Contracts.CallSetup.StoredWord
import ProvableZdr.Gate.Proof.ReceiveWeightsWord
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs ProvableZdr.Gate.Proof.Crypto CallSetup X86 X86Proofs

private theorem little64 (w : BitVec 64) : little (littleBytes 8 w.toNat) = w.toNat := by
  let bytes := (List.range 8).map (storedByte w)
  have len : bytes.length = 8 := by simp [bytes]
  have decoded : bytes.foldr (fun b acc => acc*256+b.toNat) 0 = w.toNat := by
    let b := storedByte w
    change [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7].foldr _ _ = w.toNat
    simp only [List.foldr_cons,List.foldr_nil,b,storedByte,Nat.shiftRight_eq_div_pow,
      UInt8.toNat_ofNat',Nat.reduceMul,Nat.reducePow]
    have cap := w.isLt
    omega
  have fmt : littleBytes 8 w.toNat = octets bytes := by simpa only [decoded] using littleBytes_of_fold bytes len
  rw [fmt,little,Contracts.Attempt.toList_octets]
  simpa only [Nat.add_comm,Nat.mul_comm] using decoded

private theorem bssWord {h s w} (inv : Invariant installed h s w) (on : Control.selected s) (a : BitVec 64)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x554728) :
    bytesAt s a.toNat (littleBytes 8 (memLoad s.external a 64).toNat) := by
  apply StoredWord.frame (small := (memLoad s.external a 64).isLt) _ inv on
  intro j bound
  simpa using Receive.weights_bss_word_byte inv.endpoint.refined.machine on a (memLoad s.external a 64) rfl j bound
    (by omega) (by omega)

/-- The observer and the release loads use exactly the same sixteen BSS bytes.
The two register range checks suffice to decode their nanosecond value. -/
theorem timespec_of_clock_words {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (seconds : (memLoad s.external 0x447bb0 64).toNat < 2^63)
    (nanos : (memLoad s.external 0x447bb8 64).toNat < 1000000000) :
    timespec s 0x447bb0 = some ((memLoad s.external 0x447bb0 64).toNat * 1000000000 +
      (memLoad s.external 0x447bb8 64).toNat) := by
  let sec := memLoad s.external 0x447bb0 64
  let ns := memLoad s.external 0x447bb8 64
  let low := littleBytes 8 sec.toNat
  let high := littleBytes 8 ns.toNat
  have szL : low.size = 8 := littleBytes_size _
  have szH : high.size = 8 := littleBytes_size _
  have x : bytesAt s 0x447bb0 low := bssWord inv on 0x447bb0 (by decide) (by decide)
  have y : bytesAt s (0x447bb0 + low.size) high := by
    rw [szL]; exact bssWord inv on 0x447bb8 (by decide) (by decide)
  have both := Receive.bytesAt_append x y
  unfold bytesAt at both
  rw [ByteArray.size_append,szL,szH] at both
  unfold timespec
  change (do let bytes ← memory s pid1 0x447bb0 (8+8)
             let a := little (bytes.extract 0 8)
             let b := little (bytes.extract 8 16)
             guard (a < 2^63 && b < 1000000000)
             return a*1000000000+b) = some (sec.toNat*1000000000+ns.toNat)
  rw [both]
  have first : little ((low ++ high).extract 0 8) = sec.toNat := by
    rw [ByteArray.extract_append_eq_left szL.symm]; exact little64 sec
  have second : little ((low ++ high).extract 8 16) = ns.toNat := by
    rw [ByteArray.extract_append_eq_right szL.symm (show 16 = low.size+high.size by rw [szL,szH])]
    exact little64 ns
  change (do guard (little ((low ++ high).extract 0 8) < 2^63 && little ((low ++ high).extract 8 16) < 1000000000)
             return little ((low ++ high).extract 0 8)*1000000000+little ((low ++ high).extract 8 16) : Option Nat) = _
  rw [first,second]
  have ok : (sec.toNat < 2^63 && ns.toNat < 1000000000) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true seconds,decide_eq_true nanos⟩
  rw [ok]
  rfl

end ProvableZdr.Gate.Proof.Pid1Prov
