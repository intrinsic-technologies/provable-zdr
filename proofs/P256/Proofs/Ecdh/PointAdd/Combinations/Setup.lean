import P256.Proofs.Projective.Add.Combinations.Setup
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Combinations
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem setup_run_timed [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {offset count : Nat} {bytes : List UInt8} {E : RamState → Effect}
    (pre : CalleePre s boundary 0x1051f0 96 96 920) (state : FrameState s t 96 920 632)
    (block : _root_.Crypto.TracedBlock (fun _ => some []) boundary (SetupPre (Extracted.textAddress + BitVec.ofNat 64 offset))
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 offset) bytes) E count)
    (bound : offset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom offset bytes.length = bytes)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 offset)
    (components : ∀ c ∈ (E t).components, c ∈ setupComponents t) :
    ∃ u, Advances boundary count t u ∧ FrameState s u 96 920 632 ∧ (E t).Holds t u ∧
      (∀ offset value : Nat, offset ≤ 560 →
        MontgomeryAt t (stackPtr s - BitVec.ofNat 64 offset) value →
        MontgomeryAt u (stackPtr s - BitVec.ofNat 64 offset) value) := by
  obtain ⟨u, run, ready, _, effect, _⟩ := block t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) offset bytes bound code)
    (setup_pre pre state rip)
  have agrees : AgreesExcept (setupComponents t) t u := effect.agrees.mono components
  exact ⟨u, run, setup_after pre state ready agrees, effect,
    fun _ _ h hx => setup_keep pre state agrees h hx⟩

end P256.Proofs.Projective.Add.Combinations
