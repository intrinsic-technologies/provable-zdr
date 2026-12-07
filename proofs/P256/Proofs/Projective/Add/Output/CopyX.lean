import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.Common.Field.Montgomery.Schoolbook.Compose
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Program.ScalarFrame.Copy32
import P256.Proofs.Common.EffectCompose.Memory

open P256.Proofs.Common.Field.Montgomery.Schoolbook (memLoad_memStore_rangeApart)

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)

namespace P256.Proofs.Projective.Add.Output

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def copyXBytes : List UInt8 :=
  [0x48, 0x8b, 0x44, 0x24, 0x20, 0x48, 0x89, 0x43, 0x18, 0x48, 0x8b, 0x44, 0x24, 0x18, 0x48, 0x89, 0x43, 0x10, 0x48, 0x8b, 0x44, 0x24, 0x8, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x89, 0x4b, 0x8, 0x48, 0x89, 0x3]

def copyXRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x105c04 (mov_r64_m64_effect_step 0x105c04 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 32)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x105c09 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x105c09 0x48 (by simp [RexWPrefix]) 0 (.base 3 (.d8 24)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x105c0d (mov_r64_m64_effect_step 0x105c0d 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x105c12 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x105c12 0x48 (by simp [RexWPrefix]) 0 (.base 3 (.d8 16)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x105c16 (mov_r64_m64_effect_step 0x105c16 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x105c1b (mov_r64_m64_effect_step 0x105c1b 0x48 (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x105c20 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x105c20 0x48 (by simp [RexWPrefix]) 1 (.base 3 (.d8 8)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x105c24 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x105c24 0x48 (by simp [RexWPrefix]) 0 (.base 3 .none) (by decide +kernel) rfl rfl)]

theorem copy_x_block_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode copyXRows) :
    _root_.Crypto.TracedBlock decode boundary (Copy32.Pre 0x105c04 (fun s => (Operand.reg 4 : Operand 64).read s + 8) (fun s => (Operand.reg 3 : Operand 64).read s + 0))
      (codeRange 0x105c04 copyXBytes) (Copy32.effect 0x105c27 (fun s => (Operand.reg 4 : Operand 64).read s + 8) (fun s => (Operand.reg 3 : Operand 64).read s + 0)) 8 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x105c04 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 32)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyXRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s hP
    refine ⟨hP.rip, ?_⟩
    x86_norm
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using hP.readable 24 (by simp)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5c09 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x105c09 0x48 (by simp [RexWPrefix]) 0 (.base 3 (.d8 24)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyXRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x105c04 copyXBytes 5 4
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using hP.writable 24 (by simp)
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Extracted.textAddress, copyXBytes, List.length_cons, List.length_nil, Nat.reduceAdd] using hP.codeApart 24 (by simp) 0x5c09 4 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Extracted.textAddress, copyXBytes, List.length_cons, List.length_nil, Nat.reduceAdd] using hP.codeApart 24 (by simp) 0x5c04 35 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c0d (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x105c0d 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyXRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x105c04 copyXBytes 9 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using hP.readable 16 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c12 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x105c12 0x48 (by simp [RexWPrefix]) 0 (.base 3 (.d8 16)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyXRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x105c04 copyXBytes 14 4
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using hP.writable 16 (by simp)
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Extracted.textAddress, copyXBytes, List.length_cons, List.length_nil, Nat.reduceAdd] using hP.codeApart 16 (by simp) 0x5c12 4 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Extracted.textAddress, copyXBytes, List.length_cons, List.length_nil, Nat.reduceAdd] using hP.codeApart 16 (by simp) 0x5c04 35 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c16 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x105c16 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyXRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x105c04 copyXBytes 18 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using hP.readable 0 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c1b (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x105c1b 0x48 (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyXRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x105c04 copyXBytes 23 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using hP.readable 8 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c20 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x105c20 0x48 (by simp [RexWPrefix]) 1 (.base 3 (.d8 8)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyXRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x105c04 copyXBytes 28 4
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using hP.writable 8 (by simp)
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Extracted.textAddress, copyXBytes, List.length_cons, List.length_nil, Nat.reduceAdd] using hP.codeApart 8 (by simp) 0x5c20 4 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Extracted.textAddress, copyXBytes, List.length_cons, List.length_nil, Nat.reduceAdd] using hP.codeApart 8 (by simp) 0x5c04 35 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c24 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x105c24 0x48 (by simp [RexWPrefix]) 0 (.base 3 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyXRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x105c04 copyXBytes 32 3
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using hP.writable 0 (by simp)
    · x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Extracted.textAddress, copyXBytes, List.length_cons, List.length_nil, Nat.reduceAdd] using hP.codeApart 0 (by simp) 0x5c24 3 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Extracted.textAddress, copyXBytes, List.length_cons, List.length_nil, Nat.reduceAdd] using hP.codeApart 0 (by simp) 0x5c04 35 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c27 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hP hH
  have hread (mem : Ram) (i j : Nat) (v : BitVec 64) (hi : i + 8 ≤ 32) (hj : j + 8 ≤ 32) :
      memLoad (memStore mem ((Operand.reg 3 : Operand 64).read s + 0 + BitVec.ofNat 64 i) v)
        ((Operand.reg 4 : Operand 64).read s + 8 + BitVec.ofNat 64 j) 64 =
      memLoad mem ((Operand.reg 4 : Operand 64).read s + 8 + BitVec.ofNat 64 j) 64 := by
    apply memLoad_memStore_rangeApart
    intro k hk l hl he
    apply hP.apart (i+k) (by omega) (j+l) (by omega)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.ofNat_add, BitVec.add_assoc] using he
  have h2416 := fun mem v => hread mem 24 16 v (by decide) (by decide)
  have h240 := fun mem v => hread mem 24 0 v (by decide) (by decide)
  have h248 := fun mem v => hread mem 24 8 v (by decide) (by decide)
  have h160 := fun mem v => hread mem 16 0 v (by decide) (by decide)
  have h168 := fun mem v => hread mem 16 8 v (by decide) (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at h2416 h240 h248 h160 h168
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [Copy32.effect]
  · x86_norm [Copy32.effect, h2416, h240, h248, h160, h168, BitVec.add_assoc]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [Copy32.effect]
  · x86_norm [Copy32.effect]

theorem copy_x_block [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    AdvanceTriple boundary (Copy32.Pre 0x105c04 (fun s => (Operand.reg 4 : Operand 64).read s + 8) (fun s => (Operand.reg 3 : Operand 64).read s + 0))
      (codeRange 0x105c04 copyXBytes)
      (Effect.post (Copy32.effect 0x105c27 (fun s => (Operand.reg 4 : Operand 64).read s + 8) (fun s => (Operand.reg 3 : Operand 64).read s + 0))) := by
  intro s ready loaded pre
  obtain ⟨t, run, rd, code, held, _⟩ := copy_x_block_checked boundary hout _
    (_root_.Crypto.BlockRow.ignore copyXRows).checked s ready loaded pre
  exact ⟨8, t, run, rd, code, held⟩

end P256.Proofs.Projective.Add.Output
