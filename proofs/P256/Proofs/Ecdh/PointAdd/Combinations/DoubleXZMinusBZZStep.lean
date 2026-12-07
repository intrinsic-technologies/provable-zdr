import P256.Proofs.Projective.Add.Combinations.DoubleXZMinusBZZStep
import P256.Proofs.Ecdh.PointAdd.Combinations.Timed.DoubleXZMinusBZZ
import P256.Proofs.Ecdh.PointAdd.Combinations.Setup
import P256.Proofs.Ecdh.PointAdd.Stage

set_option autoImplicit false
namespace P256.Proofs.Projective.Add.Combinations
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem DoubleXZMinusBZZ_stepTracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    { x : Nat }
    (pre : CalleePre s boundary 0x1051f0 96 96 920) (state : FrameState s t 96 920 632)
    (rip : t.RIP = 0x10580b)
    (hr15 : t.regValue .r15 = stackPtr s - 240)
    (hx : MontgomeryAt t (stackPtr s - 240) x)
    {atPC : Nat → BitVec 64 → Prop} {origin : RamState} {elapsed : Nat}
    (path : Advances boundary elapsed origin t) (arrived : atPC elapsed 0x10580b)
    (hbx : t.regValue .rbx = s.regValue .rdi)
    (step : Call.DoubleSegment s origin boundary atPC 0x10580b 3 Call.Sites.call_1034c6)
    : ∃ fuel u, Advances boundary fuel t u ∧ atPC (elapsed + fuel) 0x10581b ∧ FrameState s u 96 920 632 ∧
      u.RIP = 0x10581b ∧ MontgomeryAt u (stackPtr s - 592) ((x + x) % P256.Spec.Operations.domain.p) ∧
      (u.regValue .rbx = t.regValue .rbx ∧
       u.regValue .rbp = t.regValue .rbp ∧
       u.regValue .r12 = t.regValue .r12 ∧
       u.regValue .r13 = t.regValue .r13 ∧
       u.regValue .r14 = stackPtr s - 592 ∧
       u.regValue .r15 = t.regValue .r15) ∧
      (∀ offset value : Nat, offset ≤ 560 → 24 ≤ offset →
        (offset + 32 ≤ 592 ∨ 592 + 32 ≤ offset) →
        MontgomeryAt t (stackPtr s - BitVec.ofNat 64 offset) value →
        MontgomeryAt u (stackPtr s - BitVec.ofNat 64 offset) value) := by
  obtain ⟨v, run, frame, effect, keep⟩ := setup_run_timed pre state (offset := 0x580b)
    (DoubleXZMinusBZZ_block_timed boundary pre.outerBoundary) (by decide) (by decide +kernel) rip
    (by simp [DoubleXZMinusBZZEffect, Effect.components, setupComponents, stackPtr])
  have addr40 : stackPtr t + 40 = stackPtr s - 592 := scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 40) (by decide)
  have addr392 : stackPtr t + 392 = stackPtr s - 240 := scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 392) (by decide)
  have hxv : MontgomeryAt v (stackPtr s - 240) x := by
    exact keep 240 x (by decide) hx
  have hrdiv : v.regValue .rdi = stackPtr s - 592 := by
    exact (effect.writes.2.1).trans (scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 40) (by decide))
  have hrsiv : v.regValue .rsi = stackPtr s - 240 := by
    exact (effect.writes.1).trans hr15
  obtain ⟨fuel', u, run', tracked, frame', rip', value, saved, bytes, _⟩ :=
    step path state hbx (fun h => False.elim ((by decide : ¬ (0x10580b : BitVec 64).toNat ≤ 0x105680) h)) arrived
      v run frame effect.rip hrsiv hrdiv hxv
  refine ⟨_, u, run.trans run', tracked, frame', rip', value, ?_, ?_⟩
  · refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
    · apply (saved .rbx (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 3) (by simp [DoubleXZMinusBZZEffect, Effect.components]))
    · apply (saved .rbp (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 5) (by simp [DoubleXZMinusBZZEffect, Effect.components]))
    · apply (saved .r12 (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 12) (by simp [DoubleXZMinusBZZEffect, Effect.components]))
    · apply (saved .r13 (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 13) (by simp [DoubleXZMinusBZZEffect, Effect.components]))
    · apply (saved .r14 (by decide)).trans
      exact (effect.writes.2.2).trans (scalar_stack_address (frameOffset := 632) state.rsp (by decide) (offset := 40) (by decide))
    · apply (saved .r15 (by decide)).trans
      exact (effect.agrees.read (n := 64) (r := 15) (by simp [DoubleXZMinusBZZEffect, Effect.components]))
  · intro offset val bound low apart hx
    exact call_keep bytes (by omega) low apart (keep offset val bound hx)

end P256.Proofs.Projective.Add.Combinations
