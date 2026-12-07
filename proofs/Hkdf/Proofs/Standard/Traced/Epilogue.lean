import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Standard.Extract.Epilogue

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Extract.Epilogue.Traced

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.Field
open Hkdf.Proofs.Standard.Extract.Epilogue (Pre bytes effect)

theorem addStep [Bindings] (pc : BitVec 64) (h : pc = 0x20001791) :
    StepEffect (σ := Ram) (fun s => s.RIP = pc) (codeRange pc [0x48,0x81,0xc4,0xd8,0x1,0x0,0x0])
      (addR64Imm32Effect pc 4 472) := by
  subst h
  have add := Crypto.Compat.add_r64_imm32_effect_step 0x20001791 0x48 0xc4 472
    (by constructor <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  change StepEffect _ _ (addR64Imm32Effect 0x20001791 4 472) at add
  exact add

def epilogueRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x20001791 (addStep 0x20001791 rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001798 (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x20001798 3 (by decide +kernel)),
   _root_.Crypto.BlockRow.ofStep 0x20001799 (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x20001799 12 (by decide +kernel)),
   _root_.Crypto.BlockRow.ofStep 0x2000179b (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x2000179b 13 (by decide +kernel)),
   _root_.Crypto.BlockRow.ofStep 0x2000179d (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x2000179d 14 (by decide +kernel)),
   _root_.Crypto.BlockRow.ofStep 0x2000179f (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x2000179f 15 (by decide +kernel)),
   _root_.Crypto.BlockRow.ofStep 0x200017a1 (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x200017a1 5 (by decide +kernel))]

set_option maxHeartbeats 1000000 in
theorem run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode epilogueRows) :
    _root_.Crypto.TracedBlock decode boundary Pre (codeRange 0x20001791 bytes) effect 7 := by
  trace_advance_begin (addStep 0x20001791 rfl) using (registered _ (List.getElem_mem (l := epilogueRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro s h; exact boundary_ne_program outside (inProgram_of_textOffset 0x1798 (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x20001798 3 (by decide +kernel)) using (registered _ (List.getElem_mem (l := epilogueRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001791 bytes 7 1
  case mid =>
    intro s t hP hH hO
    refine ⟨⟨hH.rip_of (by x86_norm), MemReadable.carry hH (hO true) (addr := rspOf) (by x86_addr_obs) ?_⟩, ?_, ?_⟩
    · x86_norm
      exact hP.readable 0 (by decide)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1799 (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x20001799 12 (by decide +kernel)) using (registered _ (List.getElem_mem (l := epilogueRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001791 bytes 8 2
  case mid =>
    intro s t hP hH hO
    refine ⟨⟨hH.rip_of (by x86_norm), MemReadable.carry hH (hO true) (addr := rspOf) (by x86_addr_obs) ?_⟩, ?_, ?_⟩
    · x86_norm
      exact hP.readable 1 (by decide)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x179b (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x2000179b 13 (by decide +kernel)) using (registered _ (List.getElem_mem (l := epilogueRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001791 bytes 10 2
  case mid =>
    intro s t hP hH hO
    refine ⟨⟨hH.rip_of (by x86_norm), MemReadable.carry hH (hO true) (addr := rspOf) (by x86_addr_obs) ?_⟩, ?_, ?_⟩
    · x86_norm
      exact hP.readable 2 (by decide)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x179d (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x2000179d 14 (by decide +kernel)) using (registered _ (List.getElem_mem (l := epilogueRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001791 bytes 12 2
  case mid =>
    intro s t hP hH hO
    refine ⟨⟨hH.rip_of (by x86_norm), MemReadable.carry hH (hO true) (addr := rspOf) (by x86_addr_obs) ?_⟩, ?_, ?_⟩
    · x86_norm
      exact hP.readable 3 (by decide)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x179f (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x2000179f 15 (by decide +kernel)) using (registered _ (List.getElem_mem (l := epilogueRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001791 bytes 14 2
  case mid =>
    intro s t hP hH hO
    refine ⟨⟨hH.rip_of (by x86_norm), MemReadable.carry hH (hO true) (addr := rspOf) (by x86_addr_obs) ?_⟩, ?_, ?_⟩
    · x86_norm
      exact hP.readable 4 (by decide)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x17a1 (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Encoding.Serialize.pop_register_effect_step 0x200017a1 5 (by decide +kernel)) using (registered _ (List.getElem_mem (l := epilogueRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001791 bytes 16 1
  case mid =>
    intro s t hP hH hO
    refine ⟨⟨hH.rip_of (by x86_norm), MemReadable.carry hH (hO true)
      (addr := rspOf) (by x86_addr_obs) ?_⟩, ?_, ?_⟩
    · x86_norm
      exact hP.readable 5 (by decide)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x17a2 (by decide))
  trace_advance_finish [effect]

end Hkdf.Proofs.Standard.Extract.Epilogue.Traced
