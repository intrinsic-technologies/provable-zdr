import Crypto.RawPrefix
import Hkdf.Proofs.Common.SHA256.Return.Store

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256

open Hkdf.Spec Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.Instructions (mov_m32_r32_no_rex_effect_step)

/-- Measured PCs of the final SHA state stores, in execution order. The result
word written at tick j is (j+1) modulo eight. -/
def outputStorePC (tick : Fin 8) : BitVec 64 :=
  #[0x2000bdac, 0x2000bdb0, 0x2000bdb3, 0x2000bdb7, 0x2000bdbb, 0x2000bdbf, 0x2000bdc2, 0x2000bdc5][tick.val]'tick.isLt

def OutputStoreAt [Bindings] (initial : RamState) (tick : Fin 8) (s : RamState) : Prop :=
  s.RIP = outputStorePC tick ∧ s.regValue .rdi = initial.regValue .rdi ∧ ReadyToStep s ∧
    MemWritable s (s.regValue .rdi + BitVec.ofNat 64 (4 * ((tick.val + 1) % 8))) 4

theorem store_output_words_observed [Bindings] {initial current : RamState} {boundary : ReturnBoundary}
    {originalHash hash : Array UInt32} {input : ByteArray} {count : Nat}
    (pre : CompressionPre initial boundary originalHash input count)
    (state : OutputState initial current hash []) (rip : current.RIP = 0x2000bdac) :
    (∀ tick : Fin 8, _root_.Crypto.RawPrefix boundary current tick.val (OutputStoreAt initial tick)) ∧
    (∃ next, Advances boundary 8 current next ∧ FrameState initial next ∧
      next.RIP = 0x2000bdc7 ∧ HashStateAt next (initial.regValue .rdi) hash) := by
  obtain ⟨s1, run1, state1, rip1⟩ := output_store pre state (i := 1) (pc := 0xbdac)
    (reg := 14) (bytes := [0x44,0x89,0x77,0x04]) (by decide) rip state.registers.b
    (by decide +kernel) (by decide)
    (mov_m32_r32_effect_step 0x2000bdac 0x44 (by simp [RexNoWPrefix]) 6
      (.base 7 (.d8 4)) (by decide) rfl rfl)
  obtain ⟨s2, run2, state2, rip2⟩ := output_store pre state1 (i := 2) (pc := 0xbdb0)
    (reg := 0) (bytes := [0x89,0x47,0x08]) (by decide) rip1 state1.registers.c
    (by decide +kernel) (by decide)
    (mov_m32_r32_no_rex_effect_step 0x2000bdb0 0 (.base 7 (.d8 8)) (by decide) rfl rfl)
  obtain ⟨s3, run3, state3, rip3⟩ := output_store pre state2 (i := 3) (pc := 0xbdb3)
    (reg := 9) (bytes := [0x44,0x89,0x4f,0x0c]) (by decide) rip2 state2.registers.d
    (by decide +kernel) (by decide)
    (mov_m32_r32_effect_step 0x2000bdb3 0x44 (by simp [RexNoWPrefix]) 1
      (.base 7 (.d8 12)) (by decide) rfl rfl)
  obtain ⟨s4, run4, state4, rip4⟩ := output_store pre state3 (i := 4) (pc := 0xbdb7)
    (reg := 8) (bytes := [0x44,0x89,0x47,0x10]) (by decide) rip3 state3.registers.e
    (by decide +kernel) (by decide)
    (mov_m32_r32_effect_step 0x2000bdb7 0x44 (by simp [RexNoWPrefix]) 0
      (.base 7 (.d8 16)) (by decide) rfl rfl)
  obtain ⟨s5, run5, state5, rip5⟩ := output_store pre state4 (i := 5) (pc := 0xbdbb)
    (reg := 10) (bytes := [0x44,0x89,0x57,0x14]) (by decide) rip4 state4.registers.f
    (by decide +kernel) (by decide)
    (mov_m32_r32_effect_step 0x2000bdbb 0x44 (by simp [RexNoWPrefix]) 2
      (.base 7 (.d8 20)) (by decide) rfl rfl)
  obtain ⟨s6, run6, state6, rip6⟩ := output_store pre state5 (i := 6) (pc := 0xbdbf)
    (reg := 2) (bytes := [0x89,0x57,0x18]) (by decide) rip5 state5.registers.g
    (by decide +kernel) (by decide)
    (mov_m32_r32_no_rex_effect_step 0x2000bdbf 2 (.base 7 (.d8 24)) (by decide) rfl rfl)
  obtain ⟨s7, run7, state7, rip7⟩ := output_store pre state6 (i := 7) (pc := 0xbdc2)
    (reg := 1) (bytes := [0x89,0x4f,0x1c]) (by decide) rip6 state6.registers.h
    (by decide +kernel) (by decide)
    (mov_m32_r32_no_rex_effect_step 0x2000bdc2 1 (.base 7 (.d8 28)) (by decide) rfl rfl)
  obtain ⟨next, run8, state8, rip8⟩ := output_store pre state7 (i := 0) (pc := 0xbdc5)
    (reg := 3) (bytes := [0x89,0x1f]) (by decide) rip7 state7.registers.a
    (by decide +kernel) (by decide)
    (mov_m32_r32_no_rex_effect_step 0x2000bdc5 3 (.base 7 .none) (by decide) rfl rfl)
  have prefix2 := run1.trans run2
  have prefix3 := prefix2.trans run3
  have prefix4 := prefix3.trans run4
  have prefix5 := prefix4.trans run5
  have prefix6 := prefix5.trans run6
  have prefix7 := prefix6.trans run7
  have prefix8 := prefix7.trans run8
  constructor
  · have seen {s written} (tick : Fin 8) (st : OutputState initial s hash written)
        (pc : s.RIP = outputStorePC tick) : OutputStoreAt initial tick s :=
      ⟨pc, st.pointer, supportedMachine_readyToStep st.machine,
       st.pointer ▸ output_writable pre st.toFrameState (Nat.mod_lt _ (by decide : 0 < 8))⟩
    rintro ⟨j, hj⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨current, (advances_zero _ _ _).mpr rfl, seen _ state rip⟩
    · exact ⟨s1, run1, seen _ state1 rip1⟩
    · exact ⟨s2, prefix2, seen _ state2 rip2⟩
    · exact ⟨s3, prefix3, seen _ state3 rip3⟩
    · exact ⟨s4, prefix4, seen _ state4 rip4⟩
    · exact ⟨s5, prefix5, seen _ state5 rip5⟩
    · exact ⟨s6, prefix6, seen _ state6 rip6⟩
    · exact ⟨s7, prefix7, seen _ state7 rip7⟩
  · refine ⟨next, prefix8,
      state8.toFrameState, rip8, state8.registers.size, ?_⟩
    intro i hi
    apply loadBytes32_of_bytes (state8.words i hi ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem store_output_words [Bindings] {initial current : RamState} {boundary : ReturnBoundary}
    {originalHash hash : Array UInt32} {input : ByteArray} {count : Nat}
    (pre : CompressionPre initial boundary originalHash input count)
    (state : OutputState initial current hash []) (rip : current.RIP = 0x2000bdac) :
    ∃ next, Advances boundary 8 current next ∧ FrameState initial next ∧
      next.RIP = 0x2000bdc7 ∧ HashStateAt next (initial.regValue .rdi) hash :=
  (store_output_words_observed pre state rip).2

end Hkdf.Proofs.Common.SHA256
