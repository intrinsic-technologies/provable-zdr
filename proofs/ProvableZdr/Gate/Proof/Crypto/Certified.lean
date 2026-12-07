import ProvableZdr.Gate.Proof.Crypto.Operation
import ProvableZdr.Gate.Proof.Crypto.Invocation
import ProvableZdr.Gate.Proof.Crypto.P256Call
import ProvableZdr.Gate.Proof.Crypto.HkdfCall
import ProvableZdr.Gate.Proof.Crypto.GcmCall

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Prelude
local instance certifiedBindings : Machine.Bindings := Platform.Profile.bindings 0

open P256.Spec.Program.Routines in
private theorem p256Invocation {fn : Routine} {inputs e ret t entry}
    (c : CertifiedInvocation .p256 e ret) (site : CryptoCall .p256 e ret)
    (returned : CallReturned entry e.after t) (ready : MachineReady c.ram)
    (valid : ValidCall fn c.ram inputs) (ptr : fn.outputPointer = .rcx)
    (cap : reg e.after .r8 = 73) : Nonempty (P256Invocation e.after t fn inputs) := by
  obtain ⟨v, ⟨transfer⟩, ranges⟩ := invocationViews c site returned
  have output : v.Covers (registerRegion c.ram .rcx 73) := by
    apply ranges
    simpa [CryptoImage.output, registerRegion, v.registers, reg] using
      congrArg (Prod.mk (reg e.after .rcx)) cap
  exact ⟨⟨c.ram, v, ready.1, ready.2, valid, ptr, output, _, _, transfer⟩⟩

theorem secretCorrect (accept : P256.Gate.SecretKeyFromBytesSucceeds)
    (classify : P256.Statements.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar) :
    Returns secretOp := by
  intro h e ret t reached site returned seed seen c ready valid
  obtain ⟨inv⟩ := p256Invocation c site returned ready valid rfl seen.1.2.2.1
  exact p256SecretCall accept classify inv

theorem publicCorrect (primitive : P256.Gate.PublicKeySucceeds) : Returns publicOp := by
  intro h e ret t reached site returned sk seen c ready valid
  obtain ⟨inv⟩ := p256Invocation c site returned ready valid rfl seen.1.2.2.1
  obtain ⟨result,ok⟩ := Option.isSome_iff_exists.mp seen.2.2
  change p256Result _ _ (Hpke.publicKey sk)
  rw [ok]
  exact p256PublicCall primitive inv ok

theorem sec1Correct (accept : P256.Gate.Sec1DecodeSucceeds)
    (classify : P256.Statements.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding) :
    Returns sec1Op := by
  intro h e ret t reached site returned enc seen c ready valid
  obtain ⟨inv⟩ := p256Invocation c site returned ready valid rfl seen.1.2.2.1
  exact p256Sec1Call accept classify inv seen.2.1

theorem ecdhCorrect (primitive : P256.Gate.EcdhSucceeds) : Returns ecdhOp := by
  intro h e ret t reached site returned args seen c ready valid
  obtain ⟨inv⟩ := p256Invocation c site returned ready valid rfl seen.1.2.2.1
  obtain ⟨result,ok⟩ := Option.isSome_iff_exists.mp seen.2
  change p256Result _ _ (Hpke.dh args.1 args.2)
  rw [ok]
  exact p256EcdhCall primitive inv ok

open Hkdf.Spec.Program in
theorem extractCorrect (primitive : Hkdf.Contracts.hkdf_sha256_extract_writes_prk_of_salt_and_ikm) :
    Returns extractOp := by
  intro h e ret t reached site returned args seen c ready valid
  obtain ⟨p,valid⟩ := valid
  obtain ⟨v, ⟨transfer⟩, ranges⟩ := invocationViews c site returned
  have rip : e.after.RIP.toNat = 0x20001420 := returned.2.2.1
  apply hkdfExtractCall primitive v args.suite args.salt args.ikm args.label p valid _ ready.1 ready.2 transfer
  apply ranges
  simp [extractOp, CryptoImage.output, rip, outputRegion, registerRegion, v.registers]
  all_goals rfl

open Hkdf.Spec.Program in
theorem expandCorrect (primitive : Hkdf.Contracts.ExpandFromPrk) : Returns expandOp := by
  intro h e ret t reached site returned args seen c ready valid
  obtain ⟨p,valid⟩ := valid
  obtain ⟨v, ⟨transfer⟩, ranges⟩ := invocationViews c site returned
  have rip : e.after.RIP.toNat = 0x20001220 := returned.2.2.1
  have count : (e.after.regValue .r9).toNat = args.length := seen.2.2.2.2.2.1
  apply hkdfExpandCall primitive v args.suite args.prk args.info args.label args.length p
    seen.2.1 seen.2.2.2.2.2.2 valid _ ready.1 ready.2 transfer
  apply ranges
  simp [expandOp, CryptoImage.output, rip, expandOutputRegion, registerRegion, v.registers, count]

open AesGcm.Spec.Program in
theorem openCorrect (primitive : AesGcm.Gate.GcmOpen) : Returns openOp := by
  intro h e ret t reached site returned args seen c ready valid
  obtain ⟨v, ⟨transfer⟩, ranges⟩ := invocationViews c site returned
  have rip : e.after.RIP.toNat = 0x30001240 := returned.2.2.1
  have count : (e.after.regValue .r9).toNat = args.data.size := seen.2.2.2.2.2.2.2
  apply gcmOpenValid primitive v seen valid _ ready.1 ready.2 transfer
  apply ranges
  simp [openOp, CryptoImage.output, rip, InPlace.outputRegion, registerRegion, v.registers, count]

open AesGcm.Spec.Program in
theorem sealCorrect (primitive : AesGcm.Gate.GcmSeal) : Returns sealOp := by
  intro h e ret t reached site returned args seen c ready valid
  obtain ⟨v, ⟨transfer⟩, ranges⟩ := invocationViews c site returned
  have rip : e.after.RIP.toNat = 0x30001380 := returned.2.2.1
  have count : (e.after.regValue .r9).toNat = args.data.size := seen.1.2.2.2.2.2.2.2
  apply gcmSealValid primitive v seen.1 valid _ ready.1 ready.2 transfer
  apply ranges
  simp [sealOp, CryptoImage.output, rip, InPlace.outputRegion, registerRegion, v.registers, count]

theorem secretRuns (primitive : P256.Statements.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar) :
    Runs secretOp := by
  intro r seed ready valid
  obtain ⟨fuel, f, run, _⟩ := primitive ready.1 ready.2 valid
  exact ⟨fuel, f, run⟩

theorem publicRuns (primitive : P256.Gate.PublicKeySucceeds) : Runs publicOp := by
  intro r sk ready valid
  obtain ⟨fuel, f, run, _⟩ := primitive ready.1 ready.2 valid
  exact ⟨fuel, f, run⟩

theorem sec1Runs (primitive : P256.Statements.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding) :
    Runs sec1Op := by
  intro r enc ready valid
  obtain ⟨fuel, f, run, _⟩ := primitive ready.1 ready.2 valid
  exact ⟨fuel, f, run⟩

theorem ecdhRuns (primitive : P256.Gate.EcdhSucceeds) : Runs ecdhOp := by
  intro r args ready valid
  obtain ⟨fuel, f, run, _⟩ := primitive ready.1 ready.2 valid
  exact ⟨fuel, f, run⟩

theorem extractRuns (primitive : Hkdf.Contracts.hkdf_sha256_extract_writes_prk_of_salt_and_ikm) :
    Runs extractOp := by
  intro r args ready ⟨p, valid⟩
  obtain ⟨fuel, f, run, _⟩ := primitive ready.1 ready.2 valid
  exact ⟨fuel, f, run⟩

theorem expandRuns (primitive : Hkdf.Contracts.ExpandFromPrk) : Runs expandOp := by
  intro r args ready ⟨p, valid⟩
  obtain ⟨fuel, f, run, _⟩ := primitive ready.1 ready.2 valid
  exact ⟨fuel, f, run⟩

theorem openRuns (primitive : AesGcm.Gate.GcmOpen) : Runs openOp := by
  intro r args ready valid
  obtain ⟨fuel, f, run, _⟩ := primitive ready.1 ready.2 valid
  exact ⟨fuel, f, run⟩

theorem sealRuns (primitive : AesGcm.Gate.GcmSeal) : Runs sealOp := by
  intro r args ready valid
  obtain ⟨fuel, f, _, _, run, _⟩ := primitive ready.1 ready.2 valid
  exact ⟨fuel, f, run⟩

end ProvableZdr.Gate.Proof.Crypto
