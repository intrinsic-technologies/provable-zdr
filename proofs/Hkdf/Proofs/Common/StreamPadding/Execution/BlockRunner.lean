import Hkdf.Proofs.Common.StreamPadding.Execution.Control
import Hkdf.Proofs.Common.StreamPadding.Execution.Calls

set_option autoImplicit false

namespace Hkdf.Proofs.Common.StreamPadding.Execution
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.SHA256

/-- The padding semantics may select each callee's result together with an
invariant at its exact return tick. -/
structure BlockRunner [Bindings] (v : Variant) (initial : RamState) (boundary : ReturnBoundary)
    (inputBytes : Nat) (P : Nat → RamState → Prop) : Prop where
  copy : ∀ {tick : Nat} {s : RamState} (last : Bool),
    P tick s →
    CalleePre initial boundary v.helperEntry inputBytes v.outputBytes v.reserve →
    Running initial boundary (regions v initial) s →
    stackPtr s = base v initial →
    s.RIP = Stages.copyStart v last →
    ∃ fuel t, P (tick+fuel) t ∧ Advances boundary fuel s t ∧ ReadyToStep t ∧
      Running initial boundary (regions v initial) t ∧ (Stages.copyEffect v last s).Holds s t
  zero : ∀ {tick : Nat} {s : RamState},
    P tick s →
    CalleePre initial boundary v.helperEntry inputBytes v.outputBytes v.reserve →
    Running initial boundary (regions v initial) s →
    stackPtr s = base v initial →
    s.RIP = v.pc .zero →
    ∃ fuel t, P (tick+fuel) t ∧ Advances boundary fuel s t ∧ ReadyToStep t ∧
      Running initial boundary (regions v initial) t ∧ (Stages.zeroEffect v s).Holds s t
  length : ∀ {tick : Nat} {s : RamState},
    P tick s →
    CalleePre initial boundary v.helperEntry inputBytes v.outputBytes v.reserve →
    Running initial boundary (regions v initial) s →
    stackPtr s = base v initial →
    s.RIP = v.pc .length →
    ∃ fuel t, P (tick+fuel) t ∧ Advances boundary fuel s t ∧ ReadyToStep t ∧
      Running initial boundary (regions v initial) t ∧ (Stages.lengthEffect v s).Holds s t
  compress : ∀ {tick : Nat} {s : RamState}
    {blockBytes : ByteArray} {hash : Array UInt32} (last : Bool),
    P tick s →
    CalleePre initial boundary v.helperEntry inputBytes v.outputBytes v.reserve →
    Running initial boundary (regions v initial) s →
    stackPtr s = base v initial →
    s.RIP = v.pc (if last then .lastCall else .firstCall) →
    s.regValue .rdi = stackPtr s + BitVec.ofNat 64 v.hash →
    s.regValue .rsi = stackPtr s + BitVec.ofNat 64 v.scratch →
    s.regValue .rdx = 1 →
    (⟨(stackPtr s + BitVec.ofNat 64 v.scratch).toNat,64⟩ : MemoryRegion).HasBytes
      s.external blockBytes →
    HashStateAt s (stackPtr s + BitVec.ofNat 64 v.hash) hash →
    ∃ fuel t, P (tick+fuel) t ∧ Advances boundary fuel s t ∧ ReadyToStep t ∧
      Running initial boundary (regions v initial) t ∧
      t.RIP = v.pc (if last then .exit else .zero) ∧
      stackPtr t = stackPtr s ∧ PreservesABI s t ∧
      MemoryWriteFrame s t (writes v (stackPtr s)) ∧
      MemoryWriteFrame s t #v[
        ⟨(stackPtr s + BitVec.ofNat 64 v.hash).toNat,32⟩,
        ⟨(stackPtr s-344).toNat,344⟩] ∧
      HashStateAt t (stackPtr s + BitVec.ofNat 64 v.hash)
        (Hkdf.Proofs.NIST.SHA256.compress hash
          (Hkdf.Proofs.NIST.Encoding.octetsToBits blockBytes))

theorem BlockRunner.raw [Bindings] (v : Variant) (initial : RamState) (b : ReturnBoundary) (inputBytes : Nat) :
    BlockRunner v initial b inputBytes (fun _ _ => True) where
  copy := by
    intro tick s last cur pre running rsp rip
    obtain ⟨n,t,rest⟩ := Hkdf.Proofs.Common.StreamPadding.Execution.copy v last pre running rsp rip
    exact ⟨n,t,trivial,rest⟩
  zero := by
    intro tick s cur pre running rsp rip
    obtain ⟨n,t,rest⟩ := Hkdf.Proofs.Common.StreamPadding.Execution.zero v pre running rsp rip
    exact ⟨n,t,trivial,rest⟩
  length := by
    intro tick s cur pre running rsp rip
    obtain ⟨n,t,rest⟩ := Hkdf.Proofs.Common.StreamPadding.Execution.length v pre running rsp rip
    exact ⟨n,t,trivial,rest⟩
  compress := by
    intro tick s blockBytes hash last cur pre running rsp rip destination source count bytes words
    obtain ⟨n,t,rest⟩ := Hkdf.Proofs.Common.StreamPadding.Execution.compress v last pre running rsp rip destination source count bytes words
    exact ⟨n,t,trivial,rest⟩

end Hkdf.Proofs.Common.StreamPadding.Execution
