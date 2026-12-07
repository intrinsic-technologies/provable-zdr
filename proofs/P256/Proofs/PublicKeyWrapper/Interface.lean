import P256.Proofs.Program.WrapperMemory
import P256.Proofs.SecretKeyFromBytes.Scalar.Representation

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

structure State [bindings : Bindings] (initial t : RamState) (offset : Nat) : Prop where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial t
  bindingsSupported : MachineRamUnitStrideDecodable bindings t
  machine : SupportedIntegerMachineState bindings.processor t
  loaded : ProgramLoaded t
  directionFlag : DirectionFlagUnset t
  rsp : stackPtr t = stackPtr initial - BitVec.ofNat 64 offset
  output : t.regValue .rbx = initial.regValue .rcx
  capacity : t.regValue .r14 = initial.regValue .r8
  savedRbx : memLoad t.external (stackPtr initial - 48) 64 = initial.regValue .rbx
  savedR14 : memLoad t.external (stackPtr initial - 24) 64 = initial.regValue .r14
  savedR15 : memLoad t.external (stackPtr initial - 16) 64 = initial.regValue .r15
  returnAddress : memLoad t.external (stackPtr initial) 64 = (returnBoundary initial).rip
  otherRegisters : ∀ r ∈ [Syntax.Reg.rbp, .r12, .r13],
    memLoad t.external (stackPtr initial -
      (if r = .rbp then 8 else if r = .r12 then 40 else 32)) 64 = initial.regValue r
  allocated : ∀ a : BitVec 64, (initial.external[a]?).isSome → (t.external[a]?).isSome
  frame : MemoryWriteFrame initial t (wrapperRegions secretKeyPublicKey initial)

structure DecoderEntry [Bindings] (initial s : RamState) (input : ByteArray) : Prop extends
    State initial s 344 where
  rip : s.RIP = 0x101dcf
  inputBytes : (MemoryRegion.mk (stackPtr initial - 208).toNat 32).HasBytes s.external input

structure Serialized [Bindings] (initial s : RamState) (input : ByteArray) : Prop extends
    State initial s 344 where
  rip : s.RIP = 0x101fbe
  bytes : (MemoryRegion.mk (stackPtr initial - 344).toNat 65).HasBytes s.external
    (Keys.publicKeyOfSecret #[input])

def Result [bindings : Bindings] (initial : RamState) (input : ByteArray) : Prop :=
  ∃ (fuel : Nat) (final : RamState),
    UniqueExecution initial fuel final ∧
    SupportedIntegerMachineState bindings.processor final ∧
    MachineRamUnitStrideDecodable bindings final ∧
    CalleeSavedRegistersUnchanged initial final ∧
    DirectionFlagUnset final ∧ SuccessfulStatus final ∧
    (Keys.publicKeyOfSecret #[input]).size = 65 ∧
    MemoryWriteFrame initial final
      #v[outputRegion secretKeyPublicKey initial [input], allocatorStateRegion,
        randomSourceRegion, callStack secretKeyPublicKey initial] ∧
    readOutput secretKeyPublicKey initial final = .ok (Keys.publicKeyOfSecret #[input])

end P256.Proofs.PublicKeyWrapper
