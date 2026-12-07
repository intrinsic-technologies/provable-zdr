import P256.Proofs.Projective.Add.Combinations.BXZStep
import P256.Proofs.Ecdh.PointAdd.Combinations.Timed.BXZ
import P256.Proofs.Ecdh.PointAdd.Combinations.Setup
import P256.Proofs.Ecdh.PointAdd.Stage

set_option autoImplicit false
open P256.Proofs.Field (field_mul_correct)
namespace P256.Proofs.Projective.Add.Combinations
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem BXZ_stepTracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    { y : Nat }
    (pre : CalleePre s boundary 0x1051f0 96 96 920) (state : FrameState s t 96 920 632)
    (rip : t.RIP = 0x105951)
    (hr12 : t.regValue .r12 = 0xd89cdf6229c4bddf)
    (hy : MontgomeryAt t (stackPtr s - 336) y)
    {atPC : Nat → BitVec 64 → Prop} {origin : RamState} {elapsed : Nat}
    (path : Advances boundary elapsed origin t) (arrived : atPC elapsed 0x105951)
    (hbx : t.regValue .rbx = s.regValue .rdi)
    (step : Call.BinarySegment (fun a b => a * b % P256.Spec.Operations.domain.p) s origin boundary atPC 0x105951 11 Call.Sites.call_10364b)
    : ∃ fuel u, Advances boundary fuel t u ∧ atPC (elapsed + fuel) 0x1059a0 ∧ FrameState s u 96 920 632 ∧
      u.RIP = 0x1059a0 ∧ MontgomeryAt u (stackPtr s - 80) (P256.Spec.Operations.domain.b * y % P256.Spec.Operations.domain.p) ∧
      (u.regValue .rbx = t.regValue .rbx ∧
       u.regValue .rbp = t.regValue .rbp ∧
       u.regValue .r12 = t.regValue .r12 ∧
       u.regValue .r13 = stackPtr s - 80 ∧
       u.regValue .r14 = t.regValue .r14 ∧
       u.regValue .r15 = t.regValue .r15) ∧
      (∀ offset value : Nat, offset ≤ 560 → 24 ≤ offset →
        (offset + 32 ≤ 80 ∨ 80 + 32 ≤ offset) →
        MontgomeryAt t (stackPtr s - BitVec.ofNat 64 offset) value →
        MontgomeryAt u (stackPtr s - BitVec.ofNat 64 offset) value) := by
  obtain ⟨v, run, frame, effect, keep⟩ := setup_run_timed pre state (offset := 0x5951)
    (BXZ_block_timed boundary pre.outerBoundary) (by decide) (by decide +kernel) rip
    (by simp [BXZEffect, Effect.components, setupComponents, stackPtr])
  have w8 : (Operand.mem (stackPtr t + 8) : Operand 64).read v = t.regValue .r12 := effect.writes.2.2.2.2.2.1
  have w16 : (Operand.mem (stackPtr t + 16) : Operand 64).read v = 0xacf005cd78843090 := effect.writes.2.2.2.2.2.2.1
  have w24 : (Operand.mem (stackPtr t + 24) : Operand 64).read v = 0xe5a220abf7212ed6 := effect.writes.2.2.2.2.2.2.2.1
  have w32 : (Operand.mem (stackPtr t + 32) : Operand 64).read v = 0xdc30061d04874834 := effect.writes.2.2.2.2.2.2.2.2
  have addr8 : stackPtr t + 8 = stackPtr s - 624 := scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 8) (by decide)
  have addr296 : stackPtr t + 296 = stackPtr s - 336 := scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 296) (by decide)
  have addr552 : stackPtr t + 552 = stackPtr s - 80 := scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 552) (by decide)
  have hxv : MontgomeryAt v (stackPtr s - 624) P256.Spec.Operations.domain.b := by
    rw [← addr8]
    apply montgomeryAt_coefficient_b
    · rw [addr8]
      exact (readable_of_grow (stack_sub_readable pre.stack (by decide) (by decide)) frame.allocated).mem
    · exact (w8).trans hr12
    · rw [BitVec.add_assoc] <;> exact w16
    · rw [BitVec.add_assoc] <;> exact w24
    · rw [BitVec.add_assoc] <;> exact w32
  have hyv : MontgomeryAt v (stackPtr s - 336) y := by
    exact keep 336 y (by decide) hy
  have hrdiv : v.regValue .rdi = stackPtr s - 80 := by
    exact (effect.writes.2.2.2.1).trans (scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 552) (by decide))
  have hrsiv : v.regValue .rsi = stackPtr s - 624 := by
    exact (effect.writes.2.2.1).trans (scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 8) (by decide))
  have hrdxv : v.regValue .rdx = stackPtr s - 336 := by
    exact (effect.writes.2.1).trans (scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 296) (by decide))
  obtain ⟨fuel', u, run', tracked, frame', rip', value, saved, bytes, _⟩ :=
    step path state hbx (fun h => False.elim ((by decide : ¬ (0x105951 : BitVec 64).toNat ≤ 0x105680) h)) arrived
      v run frame effect.rip hrsiv hrdxv hrdiv hxv hyv
  refine ⟨_, u, run.trans run', tracked, frame', rip', value, ?_, ?_⟩
  · refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
    · apply (saved .rbx (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 3) (by simp [BXZEffect, Effect.components]))
    · apply (saved .rbp (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 5) (by simp [BXZEffect, Effect.components]))
    · apply (saved .r12 (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 12) (by simp [BXZEffect, Effect.components]))
    · apply (saved .r13 (by decide)).trans
      exact (effect.writes.2.2.2.2.1).trans (scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 552) (by decide))
    · apply (saved .r14 (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 14) (by simp [BXZEffect, Effect.components]))
    · apply (saved .r15 (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 15) (by simp [BXZEffect, Effect.components]))
  · intro offset val bound low apart hx
    exact call_keep bytes (by omega) low apart (keep offset val bound hx)

end P256.Proofs.Projective.Add.Combinations
