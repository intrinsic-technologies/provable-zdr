import P256.Proofs.Sec1Serialize.Tail.Selection.Load
import P256.Proofs.Sec1Serialize.Tail.Selection.Store
import P256.Proofs.Sec1Serialize.Tail.Selection.Advance

set_option autoImplicit false

namespace P256.Proofs.Sec1Serialize

open P256.Spec P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

theorem selection_start [Bindings] {s t : RamState} {boundary : ReturnBoundary} {bytes : ByteArray} {infinity : Bool}
    (entry : SelectionEntry s t boundary bytes infinity) :
    Selection.LoopState s t boundary (fun i => bytes[i]!) infinity 0 := by
  have zeroSource : Bytes t.external (stackPtr s - 184) 65 (fun _ => 0) := by
    have h := Selection.bytes_of_hasBytes entry.zeroSource
    intro i hi
    simpa only [getElem!_pos (⟨Array.replicate 65 0⟩ : ByteArray) i
        (by simpa only [ByteArray.size, Array.size_replicate] using hi),
      BitVec.ofNat_eq_ofNat, ByteArray.getElem_eq_getElem_data, Array.getElem_replicate] using h i hi
  exact
    ⟨⟨entry.state, entry.execution⟩, entry.rip, entry.choice, entry.index,
      entry.destination, Selection.bytes_of_hasBytes entry.source, zeroSource,
      fun i hi => by omega⟩

theorem selection_end [Bindings] {s t u : RamState} {boundary : ReturnBoundary} {bytes : ByteArray} {infinity : Bool}
    (entry : SelectionEntry s t boundary bytes infinity)
    (hu : Selection.LoopState s u boundary (fun i => bytes[i]!) infinity 65) :
    SelectionExit s u boundary (selectionBytes infinity bytes) := by
  refine ⟨hu.stage.toFrameState, hu.stage.execution, hu.rip, hu.destination, ?_⟩
  apply Selection.hasBytes_of_bytes
  · cases infinity
    · exact entry.source.1
    · rfl
  · intro i hi
    have h := hu.selected i hi
    cases infinity
    · exact h
    · simpa only [selectionBytes, Bool.true_eq, ↓reduceIte,
        getElem!_pos (⟨Array.replicate 65 0⟩ : ByteArray) i
        (by simpa only [ByteArray.size, Array.size_replicate] using hi),
        ByteArray.getElem_eq_getElem_data,
        BitVec.ofNat_eq_ofNat, Array.getElem_replicate] using h

theorem select_bytes_exact [Bindings] {s t : RamState}
    {boundary : ReturnBoundary} {bytes : ByteArray} {infinity : Bool}
    (pre : CalleePre s boundary 0x110d70 72 65 328)
    (entry : SelectionEntry s t boundary bytes infinity) :
    ∃ u, Advances boundary 650 t u ∧ SelectionExit s u boundary (selectionBytes infinity bytes) := by
  have loop : ∀ index, index ≤ 65 → ∃ u, Advances boundary (10*index) t u ∧
      Selection.LoopState s u boundary (fun i => bytes[i]!) infinity index := by
    intro index
    induction index with
    | zero => exact fun _ => ⟨t,rfl,selection_start entry⟩
    | succ index ih =>
      intro bound
      obtain ⟨v,advancePrefix,prev⟩ := ih (by omega)
      have hi : index < 65 := by omega
      obtain ⟨a,four,loaded⟩ := Selection.load_byte_exact pre prev hi
      obtain ⟨b,three,stored⟩ := Selection.store_selected_exact pre loaded hi
      obtain ⟨u,last,next⟩ := Selection.advance_index_exact pre stored hi
      exact ⟨u,by simpa only [Nat.mul_succ,Nat.add_assoc] using ((advancePrefix.trans four).trans three).trans last,next⟩
  obtain ⟨u,raw,done⟩ := loop 65 (by decide)
  exact ⟨u,raw,selection_end entry done⟩

theorem select_bytes [Bindings] {s t : RamState}
    {boundary : ReturnBoundary} {bytes : ByteArray} {infinity : Bool}
    (pre : CalleePre s boundary 0x110d70 72 65 328)
    (entry : SelectionEntry s t boundary bytes infinity) :
    ∃ u, SelectionExit s u boundary (selectionBytes infinity bytes) := by
  obtain ⟨u,_,exit⟩ := select_bytes_exact pre entry
  exact ⟨u,exit⟩

end P256.Proofs.Sec1Serialize
