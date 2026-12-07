import Hkdf.Proofs.NewExpand.Expand.Early
import Hkdf.Proofs.NewExpand.Expand.Positive

namespace Hkdf.Proofs.NewExpand

open Hkdf.Spec.Program X86.UserProcess

theorem expandArray [X86.Machine.Bindings] {entry : X86.Machine.RamState} {boundary : ReturnBoundary}
    {key : ByteArray} {inputs : Array Input} {length : Nat} (pre : ArrayPre entry boundary key inputs length) :
    ∃ t, ExpandResult entry t boundary key (concatenation inputs) length := by
  by_cases early : length = 0 ∨ 8160 < length
  · exact Expand.early pre.toBodyPre.entryPre key (concatenation inputs) pre.keySize early
  · obtain ⟨s, state⟩ := Expand.dispatch pre.toBodyPre.entryPre
    obtain ⟨t, saved, pc, bytes⟩ := Expand.positive pre state (by omega) (by omega)
    exact Expand.finish pre.toBodyPre.entryPre saved pc (fun _ => bytes)

end Hkdf.Proofs.NewExpand
