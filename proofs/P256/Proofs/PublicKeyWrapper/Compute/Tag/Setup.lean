import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure SetupPre (s : RamState) : Prop where
  rip : s.RIP = 0x101dcf
  writable : P256.Proofs.Common.Instructions.CrossPageStore.Writable s (stackPtr s + 68) 4
  codeApart : ∀ offset len : Nat, offset + len ≤ 118431 →
    RangeApart (stackPtr s + 68) 4 (Extracted.textAddress + BitVec.ofNat 64 offset) len

def setupBytes : List UInt8 := [0xc7,0x44,0x24,0x44,0x0,0x1,0x0,0x0]

def setupEffect (s : RamState) : Effect :=
  { rip := 0x101dd7
    writes := [⟨(.mem (stackPtr s + 68) : Operand 32), 256⟩] }

def setupRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101dcf (P256.Proofs.Common.Instructions.CrossPageStore.mov_m32_imm32_legacy_effect_step_any
    0x101dcf (.sib 4 none 0 (.d8 68)) (by decide +kernel) rfl rfl 256)]

theorem setup_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode setupRows) :
    _root_.Crypto.TracedBlock decode boundary SetupPre (codeRange 0x101dcf setupBytes) setupEffect 1 := by
  trace_advance_begin (P256.Proofs.Common.Instructions.CrossPageStore.mov_m32_imm32_legacy_effect_step_any
    0x101dcf (.sib 4 none 0 (.d8 68)) (by decide +kernel) rfl rfl 256) using (registered _ (List.getElem_mem (l := setupRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip,h.writable,h.codeApart 0x1dcf 8 (by decide)⟩
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm [stackPtr]
    exact h.codeApart 0x1dcf 8 (by decide)
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1dd7 (by decide))
  trace_advance_finish [setupEffect,stackPtr]

end P256.Proofs.PublicKeyWrapper.Compute.Tag.Entry
