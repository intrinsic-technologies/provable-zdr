import Crypto.TracedBlock
import P256.Proofs.Ecdh.Initial.Support

set_option autoImplicit false
namespace P256.Proofs.Ecdh.Initial
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame FieldCall Field

theorem registers_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {offset count : Nat} {decode : RamState → Option (List Write)} {bytes : List UInt8} {effect : RamState → Effect}
    (state : Ecdh.Frame s t)
    (block : _root_.Crypto.TracedBlock decode boundary (fun t => t.RIP = Extracted.textAddress + BitVec.ofNat 64 offset)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 offset) bytes) effect count)
    (bound : offset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom offset bytes.length = bytes)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 offset)
    (noMem : ∀ c ∈ (effect t).components, ∀ a, ¬ c.Covers a)
    (sp : .reg 4 ∉ (effect t).components)
    (hdf : Component.df ∉ (effect t).components)
    (hmxcsr : Component.mxcsr ∉ (effect t).components)
    (hfcw : Component.fcw ∉ (effect t).components) :
    ∃ u, Advances boundary count t u ∧ Ecdh.Frame s u ∧
      (effect t).Holds t u ∧ u.external = t.external := by
  obtain ⟨u,run,ready,_,result,_⟩ := block t (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) offset bytes bound code) rip
  exact ⟨u,run,state.after_registers ready result.agrees noMem sp hdf hmxcsr hfcw,result,result.agrees.external noMem⟩

end P256.Proofs.Ecdh.Initial
