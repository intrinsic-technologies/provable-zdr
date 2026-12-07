import ProvableZdr.Gate.Proof.Crypto.Slices
import ProvableZdr.Gate.Proof.Crypto.GcmModel
import ProvableZdr.Gate.Proof.Crypto.Output
import ProvableZdr.Gate.Proof.Crypto.Returned

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate LinuxUser Prelude X86 CryptoBridge AesGcm.Spec.Program

private theorem gcmOutput {s t r f b n capacity} {data : ByteArray} (v : EntryView s r)
    (bound : (InPlace.outputRegion r capacity).Bounded) (covers : v.Covers (InPlace.outputRegion r capacity))
    (limit : n ≤ capacity) (done : Done pid1 b v.watch f t)
    (read : InPlace.readOutput r f n = .ok data) : bytesAt t (reg s .r8) data := by
  have bytes := bytes_of_readOutput read
  have len : data.size = n := bytes.1
  have ptr : (r.regValue .r8).toNat = reg s .r8 := congrArg BitVec.toNat (v.registers _)
  rw [← ptr]
  apply returned_bytes done
  · have low : (r.regValue .r8).toNat + capacity < 2^32 := bound
    apply Nat.le_trans _ (show 2^32 ≤ AddressSpace.userAddressLimit by decide +kernel)
    omega
  · intro i hi
    exact covers ⟨i, by change i < capacity; omega⟩
  · rw [len]
    exact bytes

/-- Once the caller supplies the watched layout and the image certificate, the raw
decrypt theorem gives exactly the frozen LinuxUser gate result on this invocation. -/
theorem gcmOpenValid [m : Machine.Bindings] (primitive : AesGcm.Gate.GcmOpen)
    {s t r k iv aad input pc sp} (v : EntryView s r)
    (args : GcmArgs s k iv aad input)
    (valid : InPlace.ValidCall aes128gcmDecryptInPlace r ⟨k.data, args.1⟩ ⟨iv.data, args.2.1⟩ aad input input.size input.size)
    (covers : v.Covers (InPlace.outputRegion r input.size))
    (stride : MachineRamUnitStrideDecodable m r) (cpu : SupportedIntegerMachineState m.processor r)
    (certificate : CallCertificate s t r v.watch pc sp) :
    match Hpke.gcmOpen k iv aad input with
    | none => ¬ success t
    | some plain => success t ∧ bytesAt t (reg s .r8) plain := by
  let key : Vector UInt8 16 := ⟨k.data, args.1⟩
  let nonce : Vector UInt8 12 := ⟨iv.data, args.2.1⟩
  have standard : Hpke.gcmOpen k iv aad input =
      AesGcm.Spec.GCM.authenticPlaintextOfCiphertextWithTag .aes128 key nonce aad input :=
    GcmModel.openMessage key nonce aad input
  obtain ⟨_, f, run, _, _, _, _, status, result⟩ :=
    primitive stride cpu valid
  obtain ⟨b, done⟩ := certificate.returned run
  rw [standard]
  cases model : AesGcm.Spec.GCM.authenticPlaintextOfCiphertextWithTag .aes128 key nonce aad input with
  | none =>
    rw [model] at status
    intro ok
    have zero := (returned_success done).mp ok
    simp [zero] at status
  | some plain =>
    rw [model] at status result
    exact ⟨(returned_success done).mpr (beq_iff_eq.mp status),
      gcmOutput v valid.outputInMemory.1.2.1 covers (Nat.sub_le _ _) done result.2⟩

/-- The seal result is read from the entry R8 pointer, including the trailing tag. -/
theorem gcmSealValid [m : Machine.Bindings] (primitive : AesGcm.Gate.GcmSeal)
    {s t r k iv aad plain pc sp} (v : EntryView s r)
    (args : GcmArgs s k iv aad plain)
    (valid : InPlace.ValidCapacityCall aes128gcmEncryptInPlace r ⟨k.data, args.1⟩ ⟨iv.data, args.2.1⟩ aad plain (plain.size+16))
    (covers : v.Covers (InPlace.outputRegion r (plain.size+16)))
    (stride : MachineRamUnitStrideDecodable m r) (cpu : SupportedIntegerMachineState m.processor r)
    (certificate : CallCertificate s t r v.watch pc sp) :
    ∃ sealed, Hpke.gcmSeal k iv aad plain = some sealed ∧ success t ∧ bytesAt t (reg s .r8) sealed := by
  let key : Vector UInt8 16 := ⟨k.data, args.1⟩
  let nonce : Vector UInt8 12 := ⟨iv.data, args.2.1⟩
  obtain ⟨_, f, ct, tag, run, _, _, _, _, status, model, read, _⟩ := primitive stride cpu valid
  obtain ⟨_, done⟩ := certificate.returned run
  refine ⟨ct ++ ⟨tag.toArray⟩, ?_, (returned_success done).mpr status,
    gcmOutput v valid.outputInMemory.1.2.1 covers (Nat.le_refl _) done read⟩
  have standard := GcmModel.sealMessage key nonce aad plain
  rw [model] at standard
  exact standard

end ProvableZdr.Gate.Proof.Crypto
