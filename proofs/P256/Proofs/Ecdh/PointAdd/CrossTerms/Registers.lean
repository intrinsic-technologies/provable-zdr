import P256.Proofs.Projective.Add.CrossTerms.Memory
import P256.Proofs.Ecdh.CountSteps
set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)

namespace P256.Proofs.Projective.Add.CrossTerms

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem register_block_timed [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {offset length : Nat} {bytes : List UInt8} {effect : RamState → Effect}
    (_pre : CalleePre s boundary 0x1051f0 96 96 920) (state : FrameState s t 96 920 632)
    (block : _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun t => t.RIP = Extracted.textAddress + BitVec.ofNat 64 offset)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 offset) bytes) effect length)
    (bound : offset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom offset bytes.length = bytes)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 offset)
    (noMem : ∀ c ∈ (effect t).components, ∀ a, ¬ c.Covers a)
    (sp : .reg 4 ∉ (effect t).components)
    (hdf : Component.df ∉ (effect t).components := by component_not_mem)
    (hmxcsr : Component.mxcsr ∉ (effect t).components := by component_not_mem)
    (hfcw : Component.fcw ∉ (effect t).components := by component_not_mem) :
    ∃ u, Advances boundary length t u ∧ FrameState s u 96 920 632 ∧
      (effect t).Holds t u ∧ u.external = t.external := by
  obtain ⟨u, run, ready, _, result, _⟩ := block t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) offset bytes bound code) rip
  exact ⟨u, run, state.after_registers ready result.agrees noMem sp hdf hmxcsr hfcw,
    result, result.agrees.external noMem⟩

end P256.Proofs.Projective.Add.CrossTerms
