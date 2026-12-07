import Hkdf.Proofs.Common.State
import Hkdf.Proofs.Common.Machine.Interfaces

namespace Hkdf.Proofs.NewExpand

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program
open Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def writtenLength (length : Nat) : Nat :=
  if length ≤ 8160 then length else 0

/-- The shared expansion body's length dispatch and return require the caller's
stack, register arguments and code. Descriptor memory is needed only when the
body actually reads a descriptor. -/
structure ExpandEntryPre [Bindings] (s : RamState) (boundary : ReturnBoundary) (length : Nat) : Prop where
  call : CallPre s boundary 0x2000f250 #v[] #v[] 2264
  lengthArg : (s.regValue .r8).toNat = length


structure ExpandResult [bindings : Bindings] (s t : RamState) (boundary : ReturnBoundary)
    (prk info : ByteArray) (length : Nat) : Prop where
  execution : ∃ fuel, Advances boundary fuel s t
  rip : t.RIP = (returnBoundary s).rip
  rsp : t.regValue .rsp = (returnBoundary s).rsp
  machine : SupportedMachine bindings t
  abi : PreservesABI s t
  frame : MemoryWriteFrame s t #v[registerRegion s .rcx (writtenLength length), Stack.region s 2264]
  loaded : ProgramLoaded t
  allocated : ∀ a : BitVec 64, (s.external[a]?).isSome → (t.external[a]?).isSome
  status : (t.regValue .rax).setWidth 8 = (if 8160 < length then 1 else 0)
  output : length ≤ 8160 → ∃ bytes,
    RFC5869.expandFromPrk .sha256 prk info length = .ok bytes ∧
    (registerRegion s .rcx length).HasBytes t.external bytes

end Hkdf.Proofs.NewExpand
