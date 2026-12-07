import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Common.Field.Operations.Run.Compose
import Hkdf.Proofs.Common.Machine.Code
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk.Pack
open Hkdf.Spec.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Field (AdvanceTriple)

structure LayoutPre (s : RamState) : Prop where
  rip : s.RIP = 0x2000134e
  readable : ∀ i ∈ ([48,56,64,72,80,8,16,24,32,40] : List (BitVec 64)),
    MemReadable s (rspOf s + i) 8
  writable : ∀ i ∈ ([104,112,120,128,136,144,152,160,168,176] : List (BitVec 64)),
    MemWritable s (rspOf s + i) 8
  lengthWritable : MemWritable s (rspOf s + 247) 1
  codeApart : ∀ i ∈ ([104,112,120,128,136,144,152,160,168,176] : List (BitVec 64)),
    RangeApart (rspOf s + i) 8 0x2000134e 147
  lengthCodeApart : RangeApart (rspOf s + 247) 1 0x2000134e 147

def layoutBytes : List UInt8 :=
  [0x48, 0x8b, 0x44, 0x24, 0x50, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x44, 0x24, 0x48, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x44, 0x24, 0x40, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x4c, 0x24, 0x38, 0x48, 0x89, 0x8c, 0x24, 0x98, 0x0, 0x0, 0x0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x44, 0x24, 0x8, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x89, 0x44, 0x24, 0x68, 0x48, 0x89, 0x4c, 0x24, 0x70, 0x48, 0x8b, 0x44, 0x24, 0x18, 0x48, 0x89, 0x44, 0x24, 0x78, 0x48, 0x8b, 0x44, 0x24, 0x20, 0x48, 0x89, 0x84, 0x24, 0x80, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x44, 0x24, 0x28, 0x48, 0x89, 0x84, 0x24, 0x88, 0x0, 0x0, 0x0, 0xc6, 0x84, 0x24, 0xf7, 0x0, 0x0, 0x0, 0x0, 0x48, 0x8d, 0xbc, 0x24, 0xf8, 0x0, 0x0, 0x0, 0x48, 0x8d, 0x74, 0x24, 0x68, 0xb9, 0xa, 0x0, 0x0, 0x0]

def layoutEffect (s : RamState) : Effect :=
  { rip := 0x200013e1
    writes := [⟨(.reg 0 : Operand 64), (.mem (rspOf s + 40) : Operand 64).read s⟩,
      ⟨(.reg 1 : Operand 64), 10⟩,
      ⟨(.reg 7 : Operand 64), rspOf s + 248⟩,
      ⟨(.reg 6 : Operand 64), rspOf s + 104⟩,
      ⟨(.mem (rspOf s + 247) : Operand 8), 0⟩,
      ⟨(.mem (rspOf s + 176) : Operand 64), (.mem (rspOf s + 80) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 168) : Operand 64), (.mem (rspOf s + 72) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 160) : Operand 64), (.mem (rspOf s + 64) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 144) : Operand 64), (.mem (rspOf s + 48) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 152) : Operand 64), (.mem (rspOf s + 56) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 104) : Operand 64), (.mem (rspOf s + 8) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 112) : Operand 64), (.mem (rspOf s + 16) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 120) : Operand 64), (.mem (rspOf s + 24) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 128) : Operand 64), (.mem (rspOf s + 32) : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 136) : Operand 64), (.mem (rspOf s + 40) : Operand 64).read s⟩] }

def layout_runRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000134e (mov_r64_m64_effect_step 0x2000134e 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 80)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001353 (mov_m64_r64_effect_step 0x20001353 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 176)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000135b (mov_r64_m64_effect_step 0x2000135b 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001360 (mov_m64_r64_effect_step 0x20001360 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 168)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001368 (mov_r64_m64_effect_step 0x20001368 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000136d (mov_m64_r64_effect_step 0x2000136d 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 160)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001375 (mov_r64_m64_effect_step 0x20001375 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000137a (mov_r64_m64_effect_step 0x2000137a 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 56)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000137f (mov_m64_r64_effect_step 0x2000137f 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d32 152)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001387 (mov_m64_r64_effect_step 0x20001387 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 144)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000138f (mov_r64_m64_effect_step 0x2000138f 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001394 (mov_r64_m64_effect_step 0x20001394 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001399 (mov_m64_r64_effect_step 0x20001399 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000139e (mov_m64_r64_effect_step 0x2000139e 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 112)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013a3 (mov_r64_m64_effect_step 0x200013a3 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013a8 (mov_m64_r64_effect_step 0x200013a8 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013ad (mov_r64_m64_effect_step 0x200013ad 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 32)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013b2 (mov_m64_r64_effect_step 0x200013b2 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 128)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013ba (mov_r64_m64_effect_step 0x200013ba 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013bf (mov_m64_r64_effect_step 0x200013bf 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013c7 (mov_m8_imm8_effect_step 0x200013c7 (.sib 4 none 0 (.d32 247)) (by decide) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x200013cf (lea_r64_effect_step 0x200013cf 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 248)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013d7 (lea_r64_effect_step 0x200013d7 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013dc (mov_r32_imm32_effect_step 0x200013dc 0xb9 (by decide) 10)]

set_option maxHeartbeats 1800000 in
theorem layout_run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode layout_runRows) :
    _root_.Crypto.TracedBlock decode boundary LayoutPre (codeRange 0x2000134e layoutBytes) layoutEffect 24 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x2000134e 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 80)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre => intro s h; exact ⟨h.rip, h.readable 80 (by simp)⟩
  case next =>
    intro s h
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1353 (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x20001353 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 176)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 1) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 5 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 176 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 176 (by simp) a ha (5+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 176 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x135b (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x2000135b 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 2) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 13 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 72 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1360 (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x20001360 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 168)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 3) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 18 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 168 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 168 (by simp) a ha (18+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 168 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1368 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x20001368 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 4) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 26 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 64 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x136d (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x2000136d 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 160)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 5) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 31 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 160 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 160 (by simp) a ha (31+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 160 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1375 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x20001375 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 6) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 39 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 48 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x137a (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x2000137a 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 56)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 7) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 44 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 56 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x137f (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x2000137f 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d32 152)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 8) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 49 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 152 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 152 (by simp) a ha (49+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 152 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1387 (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x20001387 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 144)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 9) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 57 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 144 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 144 (by simp) a ha (57+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 144 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x138f (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x2000138f 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 10) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 65 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 8 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1394 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x20001394 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 11) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 70 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 16 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1399 (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x20001399 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 12) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 75 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 104 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 104 (by simp) a ha (75+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 104 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x139e (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x2000139e 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 112)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 13) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 80 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 112 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 112 (by simp) a ha (80+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 112 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13a3 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x200013a3 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 14) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 85 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 24 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13a8 (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x200013a8 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 15) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 90 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 120 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 120 (by simp) a ha (90+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 120 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13ad (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x200013ad 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 32)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 16) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 95 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 32 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13b2 (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x200013b2 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 128)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 17) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 100 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 128 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 128 (by simp) a ha (100+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 128 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13ba (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x200013ba 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 18) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 108 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 40 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13bf (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x200013bf 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 19) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 113 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 136 (by simp)
    · x86_norm
      intro a ha b hb
      have separate := hP.codeApart 136 (by simp) a ha (113+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 136 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13c7 (by decide))
  trace_advance_then (mov_m8_imm8_effect_step 0x200013c7 (.sib 4 none 0 (.d32 247)) (by decide) rfl rfl 0) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 20) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 121 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.lengthWritable
    · x86_norm
      intro a ha b hb
      have separate := hP.lengthCodeApart a ha (121+b) (by omega)
      simpa only [rspOf, Operand.read, BitVec.ofNat_eq_ofNat, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.reduceAdd] using separate
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.lengthCodeApart
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13cf (by decide))
  trace_advance_then (lea_r64_effect_step 0x200013cf 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 248)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 21) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 129 8)
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13d7 (by decide))
  trace_advance_then (lea_r64_effect_step 0x200013d7 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 22) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 137 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13dc (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x200013dc 0xb9 (by decide) 10) using (registered _ (List.getElem_mem (l := layout_runRows) (n := 23) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000134e layoutBytes 142 5)
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x13e1 (by decide))
  trace_advance_finish [layoutEffect, BitVec.add_zero]

end Hkdf.Proofs.ExpandFromPrk.Pack
