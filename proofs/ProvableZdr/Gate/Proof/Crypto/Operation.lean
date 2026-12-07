import ProvableZdr.Gate.Proof.Crypto.Entry
import ProvableZdr.Gate.Proof.Crypto.HkdfModel
import ProvableZdr.Gate.Proof.Invocation
import P256.Gate

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Prelude

local instance : Machine.Bindings := Platform.Profile.bindings 0

/-- The eight wrappers share a CALL/RET protocol. Each wrapper defines its own
observed arguments, raw RAM precondition and gate-visible result. -/
structure Operation (Args : Type) where
  image : CryptoImage
  entry : Nat
  sites : List Nat
  callerLayout : Edge → Prop := fun _ => True
  observed : KernelState → Args → Prop
  valid : Machine.RamState → Args → Prop
  result : KernelState → KernelState → Args → Prop

def MachineReady (r : Machine.RamState) :=
  MachineRamUnitStrideDecodable (Platform.Profile.bindings 0) r ∧
  SupportedIntegerMachineState (Platform.Profile.bindings 0).processor r

def Returns {α} (op : Operation α) : Prop :=
  ∀ {h} {e : Edge} {ret t}, Reached installed h e.before → CryptoCall op.image e ret →
    CallReturned op.entry e.after t → ∀ args, op.observed e.after args →
    ∀ c : CertifiedInvocation op.image e ret, MachineReady c.ram →
      op.valid c.ram args → op.result e.after t args

/-- Run the selected RAM witness before asking the image bridge to follow it. -/
def Runs {α} (op : Operation α) : Prop :=
  ∀ r args, MachineReady r → op.valid r args → ∃ fuel f, UniqueExecution r fuel f

def Contract {α} (op : Operation α) := Runs op ∧ Returns op

/-- The same RAM view supplies the hardware-pushed return address, the entire
output range and every readable low virtual address in PID 1. -/
structure Footprint {s r} (v : EntryView s r) (im : CryptoImage) : Prop where
  low : ∀ a : BitVec 64, a.toNat < 2^32 →
    (v.space.readByte? s.external.backing .read a.toNat).isSome → v.watch a
  /-- Identity translation uses two bare page-table pages. All other allocated
  low RAM cells used by the primitive correspond to readable process bytes. -/
  ram : ∀ a : BitVec 64, a.toNat < 2^32 → (a.toNat < 0x1000 ∨ 0x3000 ≤ a.toNat) →
    r.external[a]?.isSome → v.watch a
  returnSlot : v.Covers (Stack.returnSlot r)
  output : v.Covers ⟨(im.output s).1, (im.output s).2⟩
  /-- The complete output, including its header or authentication tag, is in
  the gate's writable PT_LOAD at the measured wrapper entry. -/
  outputPlacement : ∀ addr, CryptoBridge.inRange (im.output s) addr →
    CryptoBridge.inRange (0x408000, 0x14c728) addr

/-- The caller obligations for a CALL immediately after this history. -/
def SetupAt {α} (op : Operation α) (h : List Edge) : Prop :=
  ∀ {e : Edge} {ret w}, Reached installed h e.before → Invariant installed h e.before w →
    e.before.RIP.toNat ∈ op.sites → CryptoCall op.image e ret → e.after.RIP.toNat = op.entry →
    op.callerLayout e ∧ (∃ args, op.observed e.after args) ∧
      ∀ args, op.observed e.after args → ∃ (r : Machine.RamState) (v : EntryView e.after r),
        MachineReady r ∧ op.valid r args ∧ Footprint v op.image

/-- The source invariant also supplies the invariant at each earlier CALL, so
a setup can use a result from an earlier return in the same history. -/
def Setup {α} (op : Operation α) : Prop := ∀ {h}, SetupAt op h

private def p256Args (s : KernelState) (bs : List ByteArray) :=
  reg s .rsi = bs.length ∧ slicesAt s (reg s .rdi) (reg s .rdx) bs ∧
    reg s .r8 = 73 ∧ wordAt s (reg s .rsp+8) 0

def p256Result (s t : KernelState) : Option ByteArray → Prop
  | none => ¬ success t
  | some bs => success t ∧ wordAt t (reg s .rcx) bs.size ∧ bytesAt t (reg s .rcx+8) bs

open P256.Spec.Program.Routines in
def secretOp : Operation ByteArray where
  image := .p256
  entry := 0x1019f0
  sites := [0x401547]
  observed s seed := p256Args s [seed] ∧ seed.size = 32
  valid r seed := ValidCall P256.Spec.Program.Routines.secretKeyFromBytes r [seed]
  result s t seed := p256Result s t ((Standards.SECG.ECC.Keys.decodeSecret Hpke.domain seed).map (fun _ => seed))

open P256.Spec.Program.Routines in
def publicOp : Operation ByteArray where
  image := .p256
  entry := 0x101d10
  sites := [0x40191a, 0x402647]
  observed s sk := p256Args s [sk] ∧ sk.size = 32 ∧ (Hpke.publicKey sk).isSome
  valid r sk := ValidCall secretKeyPublicKey r [sk]
  result s t sk := p256Result s t (Hpke.publicKey sk)

open P256.Spec.Program.Routines in
def sec1Op : Operation ByteArray where
  image := .p256
  entry := 0x1017d0
  sites := [0x401efb]
  observed s enc := p256Args s [enc] ∧ enc.size = 65 ∧ enc.data[0]? = some 4
  valid r enc := ValidCall publicKeyFromSec1Bytes r [enc]
  result s t enc := p256Result s t ((Standards.SECG.ECC.Points.decodePublicKey Hpke.domain (fun _ => none) enc).map
    (Standards.SECG.ECC.Points.encodePoint Hpke.domain false))

open P256.Spec.Program.Routines in
def ecdhOp : Operation (ByteArray × ByteArray) where
  image := .p256
  entry := 0x1067c0
  sites := [0x402288]
  observed s a := p256Args s [a.1, a.2] ∧ (Hpke.dh a.1 a.2).isSome
  valid r a := ValidCall ecdhDiffieHellman r [a.1, a.2]
  result s t a := p256Result s t (Hpke.dh a.1 a.2)

structure ExtractArgs where
  suite : ByteArray
  salt : ByteArray
  label : String
  ikm : ByteArray

open Hkdf.Spec.Program in
def extractOp : Operation ExtractArgs where
  image := .hkdf
  entry := 0x20001420
  sites := [0x4034ee, 0x403fac, 0x40413d, 0x4042d7]
  observed s a := reg s .rsi = 4 ∧ slicesAt s (reg s .rdi) (reg s .rdx)
    ["HPKE-v1".toUTF8, a.suite, a.label.toUTF8, a.ikm] ∧ reg s .r8 = a.salt.size ∧
    (if a.salt.isEmpty then reg s .rcx = 0 else bytesAt s (reg s .rcx) a.salt)
  valid r a := ∃ p, ValidExtractCall hkdfSha256Extract r (if a.salt.isEmpty then none else some a.salt)
    (extractInputs p a.suite a.label a.ikm)
  result s t a := bytesAt t (reg s .r9) (Hpke.labeledExtract a.suite a.salt a.label a.ikm)

structure ExpandArgs where
  suite : ByteArray
  prk : ByteArray
  label : String
  info : ByteArray
  length : Nat

open Hkdf.Spec.Program in
def expandOp : Operation ExpandArgs where
  image := .hkdf
  entry := 0x20001220
  sites := [0x4035f6, 0x4043d8, 0x40484b, 0x404a15, 0x404f19, 0x4051b9]
  observed s a := reg s .rsi = 32 ∧ a.prk.size = 32 ∧ bytesAt s (reg s .rdi) a.prk ∧
    reg s .rcx = 5 ∧ RustSlicesAt s (reg s .rdx)
      [Hpke.be 2 a.length,"HPKE-v1".toUTF8,a.suite,a.label.toUTF8,a.info] ∧
    reg s .r9 = a.length ∧ a.length ∈ [12,16,32]
  valid r a := ∃ p, ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes r
    a.prk (expandInputs p a.suite a.label a.info a.length) a.length
  result s t a := ∃ bs, Hpke.labeledExpand a.suite a.prk a.label a.info a.length = some bs ∧
    success t ∧ bytesAt t (reg s .r8) bs

structure GcmInput where
  key : Vector UInt8 16
  nonce : Vector UInt8 12
  aad : ByteArray
  data : ByteArray

open AesGcm.Spec.Program in
def openOp : Operation GcmInput where
  image := .aesGcm
  entry := 0x30001240
  sites := [0x401256, 0x401398, 0x404d4c]
  observed s a := GcmArgs s ⟨a.key.toArray⟩ ⟨a.nonce.toArray⟩ a.aad a.data
  valid r a := InPlace.ValidCall aes128gcmDecryptInPlace r a.key a.nonce a.aad a.data a.data.size a.data.size
  result s t a := match Hpke.gcmOpen ⟨a.key.toArray⟩ ⟨a.nonce.toArray⟩ a.aad a.data with
    | none => ¬ success t
    | some plain => success t ∧ bytesAt t (reg s .r8) plain

open AesGcm.Spec.Program in
def sealOp : Operation GcmInput where
  image := .aesGcm
  entry := 0x30001380
  sites := [0x401319, 0x40659f]
  callerLayout e := 0x408000 ≤ reg e.after .rsp - aes128gcmEncryptInPlace.minStackBytes ∧
    reg e.before .rsp ≤ 0x451040 ∧ 0x5510e1 ≤ (CryptoImage.aesGcm.output e.after).1
  observed s a := GcmArgs s ⟨a.key.toArray⟩ ⟨a.nonce.toArray⟩ a.aad a.data ∧
    wordAt s (reg s .rsp+8) (a.data.size+16)
  valid r a := InPlace.ValidCapacityCall aes128gcmEncryptInPlace r a.key a.nonce a.aad a.data (a.data.size+16)
  result s t a := ∃ bs, Hpke.gcmSeal ⟨a.key.toArray⟩ ⟨a.nonce.toArray⟩ a.aad a.data = some bs ∧
    success t ∧ bytesAt t (reg s .r8) bs

/-- Only the eight entries in the release can request an image certificate. -/
def operation : CryptoBridge.Wrapper → (α : Type) × Operation α
  | .secretKey => ⟨_, secretOp⟩
  | .publicKey => ⟨_, publicOp⟩
  | .sec1 => ⟨_, sec1Op⟩
  | .ecdh => ⟨_, ecdhOp⟩
  | .extract => ⟨_, extractOp⟩
  | .expand => ⟨_, expandOp⟩
  | .openGcm => ⟨_, openOp⟩
  | .sealGcm => ⟨_, sealOp⟩

end ProvableZdr.Gate.Proof.Crypto
