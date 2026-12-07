import P256.Statements

/-! Successful machine calls used by the gate's P256 wrapper. -/

namespace P256.Gate

open P256.Spec P256.Spec.Program.Routines Prelude X86

/-- Decode the eight-byte little-endian header that precedes the payload, using
the initial output pointer and the final memory. A missing byte faults. -/
def readLength (routine : Routine) (initial final : Machine.RamState) : Except Machine.Fault Nat :=
  (List.range 8).foldrM (fun i n => do
    return n * 256 + (← readByte final ((initial.regValue routine.outputPointer).toNat + i)).toNat) 0

private theorem length_of_mapM_ok {xs : List Nat} {ys : List UInt8}
    (f : Nat → Except Machine.Fault UInt8) (h : xs.mapM f = .ok ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = Except.ok ys at h
    cases h
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hs : xs.mapM f with
      | error e => simp [hx, hs, bind, Except.bind] at h
      | ok tail =>
        simp [hx, hs, bind, Except.bind, pure, Except.pure] at h
        subst ys
        simp [ih hs]

/-- A successful upstream output read recovers its byte count from the actual header. -/
theorem readLength_of_readOutput {routine : Routine} {initial final : Machine.RamState}
    {bytes : ByteArray} (h : readOutput routine initial final = .ok bytes) :
    readLength routine initial final = .ok bytes.size := by
  change (do
    let n ← readLength routine initial final
    let bs ← (List.range n).mapM fun i =>
      readByte final ((initial.regValue routine.outputPointer).toNat + 8 + i)
    pure (ByteArray.mk bs.toArray)) = .ok bytes at h
  cases hl : readLength routine initial final with
  | error e => simp [hl, bind, Except.bind] at h
  | ok n =>
    cases hs : (List.range n).mapM (fun i =>
      readByte final ((initial.regValue routine.outputPointer).toNat + 8 + i)) with
    | error e => simp [hl, hs, bind, Except.bind] at h
    | ok bs =>
      simp [hl, hs, bind, Except.bind, pure, Except.pure] at h
      subst bytes
      have he := length_of_mapM_ok _ hs
      simpa [ByteArray.size] using congrArg (Except.ok (ε := Machine.Fault)) he.symm

/-- The shared success result. All four gate calls use an empty heap, so this
frame comprises output, both statics and the call stack. -/
def Success [bindings : Machine.Bindings] (routine : Routine) (initial : Machine.RamState)
    (inputs : List ByteArray) (expected : ByteArray) (size : Nat) : Prop :=
  ∃ (fuel : Nat) (final : Machine.RamState),
    UniqueExecution initial fuel final ∧
    SupportedIntegerMachineState bindings.processor final ∧
    MachineRamUnitStrideDecodable bindings final ∧
    CalleeSavedRegistersUnchanged initial final ∧ DirectionFlagUnset final ∧
    SuccessfulStatus final ∧ readLength routine initial final = .ok size ∧
    MemoryWriteFrame initial final
      #v[outputRegion routine initial inputs, allocatorStateRegion, randomSourceRegion,
         callStack routine initial] ∧
    readOutput routine initial final = .ok expected

def SecretKeyFromBytesSucceeds : Prop :=
  ∀ [b : Machine.Bindings] {s : Machine.RamState} {bytes result : ByteArray},
    MachineRamUnitStrideDecodable b s → SupportedIntegerMachineState b.processor s →
    ValidCall secretKeyFromBytes s [bytes] → Keys.secretFromBytes #[bytes] = some result →
    Success secretKeyFromBytes s [bytes] result 32

def PublicKeySucceeds : Prop :=
  ∀ [b : Machine.Bindings] {s : Machine.RamState} {sk : ByteArray},
    MachineRamUnitStrideDecodable b s → SupportedIntegerMachineState b.processor s →
    ValidCall secretKeyPublicKey s [sk] →
    Success secretKeyPublicKey s [sk] (Keys.publicKeyOfSecret #[sk]) 65

def Sec1DecodeSucceeds : Prop :=
  ∀ [b : Machine.Bindings] {s : Machine.RamState} {encoded result : ByteArray},
    MachineRamUnitStrideDecodable b s → SupportedIntegerMachineState b.processor s →
    ValidCall publicKeyFromSec1Bytes s [encoded] → Keys.publicKeyFromSec1 #[encoded] = some result →
    Success publicKeyFromSec1Bytes s [encoded] result 65

def EcdhSucceeds : Prop :=
  ∀ [b : Machine.Bindings] {s : Machine.RamState} {sk pk : ByteArray},
    MachineRamUnitStrideDecodable b s → SupportedIntegerMachineState b.processor s →
    ValidCall ecdhDiffieHellman s [sk, pk] →
    Success ecdhDiffieHellman s [sk, pk] (Ecdh.diffieHellman #[sk, pk]) 32

end P256.Gate
