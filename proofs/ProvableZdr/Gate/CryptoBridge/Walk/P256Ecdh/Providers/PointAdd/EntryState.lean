import P256.Proofs.Projective.Add.Entry
import P256.Proofs.Common.Field.Operations.Run.TraceFinish

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Spec P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs.Projective.Add

def entryRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x105201 (mov_r64_r64_effect_step 0x105201 0x49 0xf6 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x105204 (mov_r64_r64_effect_step 0x105204 0x48 0xfb (by simp [RexWPrefix]) rfl)]
private theorem entryMovesChecked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode entryRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x105201)
      (codeRange 0x105201 entryBytes) entryEffect 2 := by
  trace_advance_begin (mov_r64_r64_effect_step 0x105201 0x49 0xf6 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := entryRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program outside (inProgram_of_textOffset 0x5204 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x105204 0x48 0xfb (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := entryRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x105201 entryBytes 3 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x5207 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [entryEffect]
  · x86_norm [entryEffect]
    exact ⟨rfl, rfl⟩
  · intro i; cases i <;> x86_norm [entryEffect]
  · x86_norm [entryEffect]

theorem pointAddEntryExact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x1051f0 96 96 920) : ∃ t, Advances boundary 9 s t ∧ EntryState s t boundary := by
  obtain ⟨u, runU, stateU, ripU, memoryU, agreesU⟩ := frame_entry pre
  obtain ⟨t, runT, readyT, _, effectT, _⟩ := entryMovesChecked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore entryRows).checked u
    (readyToStep stateU.machine stateU.bindingsSupported)
    (programText_slice (programLoaded_codeIn stateU.loaded) 0x5201 entryBytes
      (by decide +kernel) (by decide +kernel)) ripU
  have stateT := stateU.after_registers readyT effectT.agrees
    (by simp [entryEffect, Effect.components, Component.Covers])
    (by simp [entryEffect, Effect.components])
  refine ⟨t, runU.trans runT, ⟨stateT, ⟨9, runU.trans runT⟩, effectT.rip, ?_, ?_, ?_, ?_⟩⟩
  · exact effectT.writes.2.trans (agreesU.read (n := 64) (r := 7) (by simp [saveFrame]))
  · exact effectT.writes.1.trans (agreesU.read (n := 64) (r := 6) (by simp [saveFrame]))
  · exact (effectT.agrees.external (by simp [entryEffect, Effect.components, Component.Covers])).trans
      memoryU
  · apply (agreesU.trans effectT.agrees).mono
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with h | h
    · simp only [List.mem_singleton] at h
      rcases h with h | rfl
      · exact List.mem_append.mpr (.inl h)
      · simp
    · simp only [entryEffect, Effect.components, List.map_cons, List.map_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl) | rfl <;> simp [saveFrame]

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
