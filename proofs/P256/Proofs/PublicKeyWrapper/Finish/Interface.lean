import P256.Proofs.PublicKeyWrapper.State

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

abbrev outputRegions (initial : RamState) (input : ByteArray) :=
  #v[outputRegion secretKeyPublicKey initial [input], allocatorStateRegion,
    randomSourceRegion, callStack secretKeyPublicKey initial]

structure Copied [bindings : Bindings] (initial t : RamState) (input : ByteArray)
    (entry : BitVec 64 := 0x10202b) : Prop where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial t
  bindingsSupported : MachineRamUnitStrideDecodable bindings t
  machine : SupportedIntegerMachineState bindings.processor t
  loaded : ProgramLoaded t
  directionFlag : DirectionFlagUnset t
  rsp : stackPtr t = stackPtr initial - 344
  output : t.regValue .rbx = initial.regValue .rcx
  capacity : t.regValue .r14 = initial.regValue .r8
  length : t.regValue .r15 = 65
  savedRbx : memLoad t.external (stackPtr initial - 48) 64 = initial.regValue .rbx
  savedR14 : memLoad t.external (stackPtr initial - 24) 64 = initial.regValue .r14
  savedR15 : memLoad t.external (stackPtr initial - 16) 64 = initial.regValue .r15
  returnAddress : memLoad t.external (stackPtr initial) 64 = (returnBoundary initial).rip
  otherRegisters : ∀ r ∈ [Syntax.Reg.rbp, .r12, .r13],
    memLoad t.external (stackPtr initial -
      (if r = .rbp then 8 else if r = .r12 then 40 else 32)) 64 = initial.regValue r
  allocated : ∀ a : BitVec 64, (initial.external[a]?).isSome → (t.external[a]?).isSome
  frame : MemoryWriteFrame initial t (outputRegions initial input)
  rip : t.RIP = entry
  bytes : (MemoryRegion.mk (initial.regValue .rcx + 8).toNat 65).HasBytes t.external
    (Keys.publicKeyOfSecret #[input])

end P256.Proofs.PublicKeyWrapper.Finish
