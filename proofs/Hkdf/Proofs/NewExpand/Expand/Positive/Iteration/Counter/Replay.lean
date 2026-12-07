import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Counter.Frame
import Hkdf.Proofs.NewExpand.Expand.CompressionSelection
import Hkdf.Proofs.NewExpand.Expand.CopyInvocation

set_option autoImplicit false
namespace Hkdf.Proofs.NewExpand.Expand.Counter
open Hkdf.Spec.Program X86 X86.Machine X86.UserProcess X86Proofs

/-- Observations at the actual machine states selected by the counter-byte update.
The full-tail case calls memcpy and SHA before joining the short-tail case for the final context copy. -/
structure Replay [Bindings] (P : RamState → Prop) (entry : RamState) (boundary : ReturnBoundary) : Prop where
  prepare {s u t} : P s → s.RIP = 0x2000f8a0 → Advances boundary 4 s u → stackPtr s = base entry →
    stackPtr u = base entry → u.RIP = 0x2000f8b9 → Advances boundary 9 s t → P t
  short {s t : RamState} {tail : Nat} : P s → s.RIP = 0x2000f920 → stackPtr s = base entry →
    tail < 63 → s.regValue .rax = BitVec.ofNat 64 tail → Advances boundary 4 s t → P t
  copyByte {s u t : RamState} : P s → s.RIP = 0x2000f8ce → Advances boundary 6 s u → stackPtr u = base entry →
    u.RIP = 0x2000f8e7 → u.regValue .r12 = 0x2000dd60 → u.regValue .rsi = base entry+80 →
    u.regValue .rdi = base entry+335 → CopyInvocation boundary u t (u.regValue .rsi) (u.regValue .rdi) 1 0 → P t
  increment {s t : RamState} : P s → s.RIP = 0x2000f8ea → stackPtr s = base entry → Advances boundary 1 s t → P t
  hash {s u : RamState} {words : Array UInt32} {bytes : ByteArray} : P s → s.RIP = 0x2000f8f2 →
    Advances boundary 4 s u → stackPtr u = base entry → u.RIP = 0x2000f90a →
    u.regValue .rdi = base entry+336 → u.regValue .rsi = base entry+272 → SelectCompression boundary u words bytes 1 P
  afterHash {s t : RamState} : P s → s.RIP = 0x2000f90f → Advances boundary 2 s t → P t
  finish {s t : RamState} : P s → s.RIP = 0x2000f934 → stackPtr s = base entry → Advances boundary 7 s t → P t
  clone {s t : RamState} : P s → s.RIP = 0x2000f958 → stackPtr s = base entry → s.regValue .rbx = 0x2000dd60 →
    s.regValue .rsi = base entry+272 → s.regValue .rdi = base entry+80 →
    CopyInvocation boundary s t (s.regValue .rsi) (s.regValue .rdi) 144 0 → P t

theorem Replay.any [Bindings] (entry : RamState) (boundary : ReturnBoundary) : Replay (fun _ => True) entry boundary := by
  constructor
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro s u words bytes _ _ _ _ _ _ _
    exact SelectCompression.any _ _ _ _ _
  · intros; trivial
  · intros; trivial
  · intros; trivial

end Hkdf.Proofs.NewExpand.Expand.Counter
