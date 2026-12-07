import ProvableZdr.Gate.Proof.Crypto.ArrayOutput
import ProvableZdr.Gate.Proof.Crypto.P256Model
import ProvableZdr.Gate.Proof.Crypto.Returned
import ProvableZdr.Gate.Proof.Crypto.Operation

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate X86 Prelude LinuxUser P256.Spec.Program.Routines

/-- The two status-decoding operations and the shared success operations consume
the same watched output geometry and first-return certificate. -/
structure P256Invocation [m : Machine.Bindings] (s t : KernelState) (fn : Routine)
    (inputs : List ByteArray) where
  ram : Machine.RamState
  view : EntryView s ram
  stride : MachineRamUnitStrideDecodable m ram
  cpu : SupportedIntegerMachineState m.processor ram
  valid : ValidCall fn ram inputs
  ptr : fn.outputPointer = .rcx
  covers : view.Covers (registerRegion ram .rcx 73)
  pc : Nat
  sp : Nat
  transfer : CallCertificate s t ram view.watch pc sp

private theorem observedResult [Machine.Bindings] {s t fn inputs}
    (c : P256Invocation s t fn inputs) {bs : ByteArray} {n : Nat}
    (accepted : fn.accepts inputs.toArray = true) (small : n ≤ 65) (ok : P256.Gate.Success fn c.ram inputs bs n) :
    success t ∧ wordAt t (reg s .rcx) bs.size ∧ bytesAt t (reg s .rcx+8) bs := by
  obtain ⟨fuel, f, run, _, _, _, _, status, length, _, output⟩ := ok
  obtain ⟨b, done⟩ := c.transfer.returned run
  have rawLen := P256.Gate.readLength_of_readOutput output
  have size : bs.size = n := Except.ok.inj (rawLen.symm.trans length)
  let a := (c.ram.regValue .rcx).toNat
  have base : a = reg s .rcx := congrArg BitVec.toNat (c.view.registers _)
  obtain ⟨slices, checked⟩ := c.valid
  have low := (checked.outputInMemoryIfAccepted accepted).2.1
  change (c.ram.regValue fn.outputPointer).toNat + (8 + fn.outputBytes inputs.toArray) < 2^32 at low
  rw [c.ptr] at low
  have user : 2^32 + 73 ≤ AddressSpace.userAddressLimit := by decide +kernel
  have limit : a + 73 ≤ AddressSpace.userAddressLimit := by dsimp [a]; omega
  refine ⟨(returned_success done).mpr status, ?_, ?_⟩
  · unfold wordAt
    rw [← base]
    apply returned_bytes done
    · rw [littleBytes_size]
      omega
    · intro i hi
      rw [littleBytes_size] at hi
      exact c.covers ⟨i, by change i < 73; omega⟩
    · rw [littleBytes_size]
      simpa [a, c.ptr] using p256Header rawLen
  · rw [← base]
    apply returned_bytes done
    · omega
    · intro i hi
      have w := c.covers ⟨8+i, by change 8+i < 73; omega⟩
      simpa only [registerRegion, Nat.add_assoc] using w
    · simpa [a, c.ptr] using p256Output output

private theorem rejected [Machine.Bindings] {s t fn inputs} (c : P256Invocation s t fn inputs)
    {f fuel} (run : UniqueExecution c.ram fuel f) (nonzero : (f.regValue .rax).setWidth 32 = 1) :
    ¬ success t := by
  obtain ⟨_, done⟩ := c.transfer.returned run
  intro ok
  have eq := (returned_success done).mp ok
  simp [nonzero] at eq

theorem p256PublicCall [Machine.Bindings] (primitive : P256.Gate.PublicKeySucceeds)
    {s t sk result} (c : P256Invocation s t secretKeyPublicKey [sk]) (valid : Hpke.publicKey sk = some result) :
    success t ∧ wordAt t (reg s .rcx) result.size ∧ bytesAt t (reg s .rcx+8) result := by
  rw [← publicModel valid]
  exact observedResult c rfl (by decide) (primitive c.stride c.cpu c.valid)

theorem p256EcdhCall [Machine.Bindings] (primitive : P256.Gate.EcdhSucceeds)
    {s t sk enc result} (c : P256Invocation s t ecdhDiffieHellman [sk,enc]) (valid : Hpke.dh sk enc = some result) :
    success t ∧ wordAt t (reg s .rcx) result.size ∧ bytesAt t (reg s .rcx+8) result := by
  rw [← ecdhModel valid]
  exact observedResult c rfl (by decide) (primitive c.stride c.cpu c.valid)

theorem p256SecretCall [Machine.Bindings] (accept : P256.Gate.SecretKeyFromBytesSucceeds)
    (classify : P256.Statements.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar)
    {s t seed} (c : P256Invocation s t secretKeyFromBytes [seed]) :
    p256Result s t ((Standards.SECG.ECC.Keys.decodeSecret Hpke.domain seed).map (fun _ => seed)) := by
  rw [← secretModel]
  cases model : P256.Spec.Keys.secretFromBytes #[seed] with
  | some bs => exact observedResult c (by change (P256.Spec.Keys.secretFromBytes #[seed]).isSome = true; rw [model]; rfl) (by decide) (accept c.stride c.cpu c.valid model)
  | none =>
    obtain ⟨_, _, run, _, _, _, _, result⟩ := classify c.stride c.cpu c.valid
    rw [model] at result
    exact rejected c run result.1

theorem p256Sec1Call [Machine.Bindings] (accept : P256.Gate.Sec1DecodeSucceeds)
    (classify : P256.Statements.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding)
    {s t enc} (c : P256Invocation s t publicKeyFromSec1Bytes [enc]) (len : enc.size = 65) :
    p256Result s t ((Standards.SECG.ECC.Points.decodePublicKey Hpke.domain (fun _ => none) enc).map
      (Standards.SECG.ECC.Points.encodePoint Hpke.domain false)) := by
  rw [← sec1Model enc len]
  cases model : P256.Spec.Keys.publicKeyFromSec1 #[enc] with
  | some bs => exact observedResult c (by change (P256.Spec.Keys.publicKeyFromSec1 #[enc]).isSome = true; rw [model]; rfl) (by decide) (accept c.stride c.cpu c.valid model)
  | none =>
    obtain ⟨_, _, run, _, _, _, _, result⟩ := classify c.stride c.cpu c.valid
    rw [model] at result
    exact rejected c run result.1

end ProvableZdr.Gate.Proof.Crypto
