import ProvableZdr.Spec.Gate.Statements
import LinuxUserProofs.Process.EngineProjection

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate
open Standards.SECG.ECC.Encoding

theorem be_size (n v : Nat) : (Hpke.be n v).size = n := by
  simp [natToOctets, ByteArray.size]

theorem u64_roundtrip (i : Nat) (bounded : i < 2^64) : Hpke.fromBE (Hpke.be 8 i) = i := by
  unfold Hpke.fromBE Hpke.be octetsToNat natToOctets
  rw [← Array.foldl_toList]
  simp only [Array.toList_map, Array.toList_range]
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp [UInt8.toNat_ofNat', Nat.reducePow, Nat.reduceSub] <;> omega

theorem counter_nonce_inj {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (eq : nonce 0 i = nonce 0 j) : i = j := by
  have bytes : Hpke.be 8 i = Hpke.be 8 j :=
    (ByteArray.append_right_inj _).mp eq
  exact (u64_roundtrip _ hi).symm.trans ((congrArg Hpke.fromBE bytes).trans (u64_roundtrip _ hj))

theorem ready_ne_counter (i : Nat) : readyNonce ≠ nonce 0 i := by
  intro e
  have h := congrArg (fun b : ByteArray => b.data[0]?) e
  rw [show readyNonce.data[0]? = some 255 by decide] at h
  simp [nonce, ByteArray.data_append, natToOctets] at h

theorem frameOf_size (ending : Ending) (output : ByteArray) :
    (frameOf ending output).size = frameSize := by
  unfold frameOf
  generalize (if ending == Ending.notStarted then ByteArray.empty else output) = out
  have z (n : Nat) : (zeros n).size = n := by simp [zeros, ByteArray.size]
  simp [frameSize, be_size, z, ByteArray.size_extract,
    show "ZR3".utf8ByteSize = 3 by decide]
  omega

theorem wire_size (f : Frame) : f.encode.size = 8 + f.body.size := by
  simp [Frame.encode, be_size, show "ZG1".utf8ByteSize = 3 by decide]

theorem gcmSeal_size {key iv aad p ct : ByteArray} (res : Hpke.gcmSeal key iv aad p = some ct) :
    ct.size = p.size + 16 := by
  unfold Hpke.gcmSeal at res
  simp only [bind, Option.bind_eq_some_iff] at res
  obtain ⟨_, _, cipher, _, h⟩ := res
  have eq := Option.some.inj h
  rw [← eq]
  simp only [ByteArray.size, Array.size_append, Vector.size_toArray]

theorem ready_size {k f} (h : sealReady k = some f) : f.body.size = 21 := by
  change (Hpke.gcmSeal k.rep readyNonce readyAAD "READY".toUTF8).bind
    (fun ct => some ⟨0x85,ct⟩) = some f at h
  obtain ⟨ct, status, eq⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj eq
  exact gcmSeal_size status |>.trans (by decide)

theorem reply_size {k i p f} (h : sealRep k i p = some f) :
    p.size = 13857 ∧ f.body.size = 13881 := by
  by_cases ok : i < 2^64 ∧ p.size = frameSize
  · obtain ⟨hi,hp⟩ := ok
    cases hs : Hpke.gcmSeal k.rep (nonce 0 i) repAAD p <;>
      simp [sealRep, hi, hp, hs, guard, pure, bind, Option.bind] at h
    subst f
    have plain : p.size = 13857 := hp.trans (by decide)
    exact ⟨plain, by simp [be_size, gcmSeal_size hs, plain]⟩
  · simp [sealRep, Bool.and_eq_true, ok, guard, failure, Alternative.failure, bind, Option.bind] at h

/-- Counter budget for the complete frames and the reserved, possibly partial frame.
The next unused index can equal 2^64 only after the last legal REP. -/
inductive NonceSchedule : List ByteArray → Bool → Nat → Prop
  | empty : NonceSchedule [] false 0
  | ready : NonceSchedule [readyNonce] true 0
  | reply {ns i} : NonceSchedule ns true i → i < 2^64 →
      NonceSchedule (ns ++ [nonce 0 i]) true (i+1)

theorem NonceSchedule.used {ns ready i} (s : NonceSchedule ns ready i) :
    ∀ n ∈ ns, n = readyNonce ∨ ∃ j < i, j < 2^64 ∧ n = nonce 0 j := by
  induction s with
  | empty => simp
  | ready => simp
  | @reply ns i _ bound ih =>
    intro n mem
    rcases List.mem_append.mp mem with mem | mem
    · rcases ih n mem with eq | ⟨j, lt, hi, eq⟩
      · exact .inl eq
      · exact .inr ⟨j, by omega, hi, eq⟩
    · exact .inr ⟨i, by omega, bound, List.mem_singleton.mp mem⟩

theorem NonceSchedule.distinct {ns ready i} (s : NonceSchedule ns ready i) : ns.Nodup := by
  induction s with
  | empty => simp
  | ready => simp
  | @reply ns i hist bound ih =>
    rw [List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro n mem a last eq
    obtain rfl := List.mem_singleton.mp last
    subst n
    rcases hist.used _ mem with eq | ⟨j, lt, hj, eq⟩
    · exact ready_ne_counter i eq.symm
    · exact (Nat.ne_of_gt lt) (counter_nonce_inj bound hj eq)

end ProvableZdr.Gate.Proof
