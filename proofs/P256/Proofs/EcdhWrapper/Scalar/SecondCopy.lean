import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.Common.Field.Montgomery.Schoolbook.Compose
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Program.ScalarFrame.Copy32

set_option autoImplicit false

open P256.Proofs.Common.Field.Montgomery.Schoolbook (memLoad_memStore_rangeApart)
open P256.Proofs.Common.Field (AdvanceTriple)

namespace P256.Proofs.EcdhWrapper.Scalar.SecondCopy

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def source := fun s : RamState => (Operand.reg 4 : Operand 64).read s + 312
def destination := fun s : RamState => (Operand.reg 4 : Operand 64).read s + 344
def bytes : List UInt8 :=
  [72, 139, 132, 36, 80, 1, 0, 0, 72, 137, 132, 36, 112, 1, 0, 0, 72, 139, 132, 36, 72, 1, 0, 0, 72, 137, 132, 36, 104, 1, 0, 0, 72, 139, 132, 36, 56, 1, 0, 0, 72, 139, 140, 36, 64, 1, 0, 0, 72, 137, 140, 36, 96, 1, 0, 0, 72, 137, 132, 36, 88, 1, 0, 0]

theorem loaded {s : RamState} (h : ProgramLoaded s) :
    CodeIn (codeRange 0x106976 bytes) s :=
  programText_slice (programLoaded_codeIn h) 0x6976 _
    (by decide) (by decide +kernel)

def copyRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x106976 (mov_r64_m64_effect_step 0x106976 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 336)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10697e (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x10697e 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 368)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x106986 (mov_r64_m64_effect_step 0x106986 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 328)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10698e (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x10698e 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 360)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x106996 (mov_r64_m64_effect_step 0x106996 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 312)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10699e (mov_r64_m64_effect_step 0x10699e 0x48
    (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d32 320)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x1069a6 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x1069a6 0x48
    (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d32 352)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x1069ae (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x1069ae 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 344)) (by decide +kernel) rfl rfl)]

theorem copy_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode copyRows) :
    _root_.Crypto.TracedBlock decode boundary (Copy32.Pre 0x106976 source destination)
      (codeRange 0x106976 bytes) (Copy32.effect 0x1069b6 source destination) 8 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x106976 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 336)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s hP
    refine ⟨hP.rip,?_⟩
    x86_norm
    simpa only [source,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.readable 24 (by simp)
  case next =>
    intro _ _
    exact boundary_ne_program outside (inProgram_of_textOffset 0x697e (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x10697e 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 368)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x106976 bytes 8 8
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm
      simpa only [destination,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.writable 24 (by simp)
    · x86_norm
      simpa only [destination,Extracted.textAddress,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
        hP.codeApart 24 (by simp) 0x697e 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      simpa only [destination,Extracted.textAddress,bytes,List.length_cons,List.length_nil,
        Nat.reduceAdd,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.codeApart 24 (by simp) 0x6976 64 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x6986 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x106986 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 328)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x106976 bytes 16 8
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,?_,?_⟩
    · x86_norm
      simpa only [source,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.readable 16 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x698e (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x10698e 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 360)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x106976 bytes 24 8
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm
      simpa only [destination,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.writable 16 (by simp)
    · x86_norm
      simpa only [destination,Extracted.textAddress,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
        hP.codeApart 16 (by simp) 0x698e 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      simpa only [destination,Extracted.textAddress,bytes,List.length_cons,List.length_nil,
        Nat.reduceAdd,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.codeApart 16 (by simp) 0x6976 64 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x6996 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x106996 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 312)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x106976 bytes 32 8
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,?_,?_⟩
    · x86_norm
      simpa only [source,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.readable 0 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x699e (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x10699e 0x48
    (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d32 320)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x106976 bytes 40 8
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,?_,?_⟩
    · x86_norm
      simpa only [source,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.readable 8 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x69a6 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x1069a6 0x48
    (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d32 352)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x106976 bytes 48 8
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm
      simpa only [destination,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.writable 8 (by simp)
    · x86_norm
      simpa only [destination,Extracted.textAddress,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
        hP.codeApart 8 (by simp) 0x69a6 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      simpa only [destination,Extracted.textAddress,bytes,List.length_cons,List.length_nil,
        Nat.reduceAdd,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.codeApart 8 (by simp) 0x6976 64 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x69ae (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x1069ae 0x48
    (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d32 344)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x106976 bytes 56 8
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm
      simpa only [destination,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.writable 0 (by simp)
    · x86_norm
      simpa only [destination,Extracted.textAddress,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
        hP.codeApart 0 (by simp) 0x69ae 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      simpa only [destination,Extracted.textAddress,bytes,List.length_cons,List.length_nil,
        Nat.reduceAdd,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hP.codeApart 0 (by simp) 0x6976 64 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x69b6 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hP hH
  have hread (mem : Ram) (i j : Nat) (v : BitVec 64)
      (hi : i+8 ≤ 32) (hj : j+8 ≤ 32) :
      memLoad (memStore mem (destination s+BitVec.ofNat 64 i) v)
        (source s+BitVec.ofNat 64 j) 64 = memLoad mem (source s+BitVec.ofNat 64 j) 64 := by
    apply memLoad_memStore_rangeApart
    intro k hk l hl he
    apply hP.apart (i+k) (by omega) (j+l) (by omega)
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using he
  have h24_16 := fun mem v => hread mem 24 16 v (by decide) (by decide)
  have h24_0 := fun mem v => hread mem 24 0 v (by decide) (by decide)
  have h24_8 := fun mem v => hread mem 24 8 v (by decide) (by decide)
  have h16_0 := fun mem v => hread mem 16 0 v (by decide) (by decide)
  have h16_8 := fun mem v => hread mem 16 8 v (by decide) (by decide)
  simp only [source,destination,BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at h24_16 h24_0 h24_8 h16_0 h16_8
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [Copy32.effect]
  · x86_norm [Copy32.effect,source,destination,h24_16, h24_0, h24_8, h16_0, h16_8,BitVec.add_assoc,BitVec.add_zero]
    all_goals (repeat constructor <;> rfl)
  · intro i
    cases i <;> x86_norm [Copy32.effect]
  · x86_norm [Copy32.effect,source,destination,BitVec.add_assoc]

end P256.Proofs.EcdhWrapper.Scalar.SecondCopy
