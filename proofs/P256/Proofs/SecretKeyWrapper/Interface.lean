import P256.Proofs.Program.WrapperMemory
import P256.Proofs.Program.SaveRegisters
import P256.Proofs.SecretKeyFromBytes.Scalar.Representation
import P256.Spec
import P256.Proofs.Program.Interface

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec.Program.Routines P256.Proofs.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs

open P256.Spec

structure InlineState [bindings : Bindings] (initial t : RamState) : Prop where
  bindingsSupported : MachineRamUnitStrideDecodable bindings t
  machine : SupportedIntegerMachineState bindings.processor t
  loaded : ProgramLoaded t
  directionFlag : DirectionFlagUnset t
  rsp : stackPtr t = stackPtr initial - 216
  output : t.regValue .rbx = initial.regValue .rcx
  capacity : t.regValue .r14 = initial.regValue .r8
  saved : ∀ entry ∈ savedRegisters,
    memLoad t.external (stackPtr initial - BitVec.ofNat 64 entry.2) 64 =
      initial.regValue entry.1
  returnAddress : memLoad t.external (stackPtr initial) 64 = (returnBoundary initial).rip
  allocated : ∀ a : BitVec 64, (initial.external[a]?).isSome → (t.external[a]?).isSome
  frame : MemoryWriteFrame initial t (wrapperRegions secretKeyFromBytes initial)

structure InlineEntry [Bindings] (initial s : RamState) (input : ByteArray) : Prop extends
    InlineState initial s where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial s
  rip : s.RIP = 0x101a9a
  inputBytes : (MemoryRegion.mk (stackPtr initial - 144).toNat 32).HasBytes s.external input

structure InlineDecoded [Bindings] (initial s : RamState) (input : ByteArray) : Prop extends
    InlineState initial s where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial s
  result : match Keys.secretOfBytes input with
    | none => s.RIP = 0x101c08
    | some d => s.RIP = 0x101c1f ∧
      s.regValue .r15 = BitVec.ofNat 64 d ∧
      s.regValue .r12 = BitVec.ofNat 64 (d / 2^64) ∧
      s.regValue .r13 = BitVec.ofNat 64 (d / 2^128) ∧
      s.regValue .rbp = BitVec.ofNat 64 (d / 2^192)

def InlineEntryContract (bindings : Bindings) : Prop :=
  ∀ (initial : RamState) (input : ByteArray),
    MachineRamUnitStrideDecodable bindings initial →
    SupportedIntegerMachineState bindings.processor initial →
    ValidCall secretKeyFromBytes initial [input] →
    ∃ s, InlineEntry initial s input

def InlineDecodeContract (bindings : Bindings) : Prop :=
  ∀ (initial s : RamState) (input : ByteArray),
    MachineRamUnitStrideDecodable bindings initial →
    SupportedIntegerMachineState bindings.processor initial →
    ValidCall secretKeyFromBytes initial [input] →
    InlineEntry initial s input → ∃ t, InlineDecoded initial t input

def InlineResult [bindings : Bindings] (initial : RamState) (input : ByteArray) : Prop :=
  ∃ (fuel : Nat) (final : RamState),
    UniqueExecution initial fuel final ∧
    SupportedIntegerMachineState bindings.processor final ∧
    MachineRamUnitStrideDecodable bindings final ∧
    CalleeSavedRegistersUnchanged initial final ∧
    DirectionFlagUnset final ∧
    match Keys.secretFromBytes #[input] with
    | some result =>
      SuccessfulStatus final ∧
      MemoryWriteFrame initial final
        #v[outputRegion secretKeyFromBytes initial [input], allocatorStateRegion,
          randomSourceRegion, callStack secretKeyFromBytes initial] ∧
      readOutput secretKeyFromBytes initial final = .ok result
    | none =>
      FailureStatus final invalidSecretKeyStatus ∧
      MemoryWriteFrame initial final
        #v[allocatorStateRegion, randomSourceRegion, callStack secretKeyFromBytes initial]

def InlineFinishContract (bindings : Bindings) : Prop :=
  ∀ (initial s : RamState) (input : ByteArray),
    MachineRamUnitStrideDecodable bindings initial →
    SupportedIntegerMachineState bindings.processor initial →
    ValidCall secretKeyFromBytes initial [input] →
    InlineDecoded initial s input → InlineResult initial input


end P256.Proofs.SecretKeyWrapper
