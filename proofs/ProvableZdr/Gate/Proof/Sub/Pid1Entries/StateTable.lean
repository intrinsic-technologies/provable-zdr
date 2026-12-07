import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateSupply
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FailLane
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinal
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupRows
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400400

/-! # The last store groups of `StateStep` from the ranges

`stateStep_of_spill` leaves three store groups as premises. The range facts discharge
them for the state byte `0x5510e0`:
* `gate_phase`'s loops (`SlotLoose.phaseLoopPCs`): the decrypt-failure wipe writes inside
  `[0x4510c8, 0x5510d1)`, the zero loop inside `[0x44e040, 0x451040)`, the pipe-close store inside
  `[0x451080, 0x451098)` (`PhaseLoops`' `StoreWithin` facts);
* `memset`/`memcpy` and `Request::cleanup` (`SlotLoose.libStorePCs`): the `rep` stores keep
  `RepClear` (`[8, 0x5510e9)` off the phase stack, `LibStores.rep_keeps`), the pipe store
  `0x400487` keeps everything off `[0x451080, 0x451098)` (`LibStores.cleanup_400487`);
* the cleanup's lane clear `0x40042e` writes `[0x451098, 0x4510a0)`, with `rbp = 0x451080`
  (`LibStores.rbp_body`; a copy of `LibStores.cleanup_40042e`).

With `failLaneRbx_holds` (`FailLane.lean`), `StateStep` follows from the output spill word alone
(`stateStep_of_spill_all`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup WriteCensus
open Sub.Kept

theorem keeps_of_q {Q : Nat → Prop} {pc : Nat} (k : LibStores.StoreKeepsQ Q pc)
    (q : Q stateAddr) : StateKeeps pc :=
  fun inv parts past sel ip step => k inv parts past sel ip step stateAddr q

theorem keeps_of_within {pc lo hi : Nat} (st : PhaseLoops.StoreWithin pc lo hi)
    (miss : stateAddr < lo ∨ hi ≤ stateAddr) : StateKeeps pc :=
  fun inv _ _ sel ip step => st inv sel ip step stateAddr miss

/-- The stores of `gate_phase`'s three loops keep the state byte. -/
theorem phase_state : ∀ pc ∈ SlotLoose.phaseLoopPCs, StateKeeps pc := by
  intro pc mem
  have m := List.all_eq_true.mp SlotLoose.phase_in pc mem
  rw [List.contains_iff_mem] at m
  rcases PhaseLoops.phaseLoopPCs_split pc m with d | z | rfl
  · exact @keeps_of_within pc _ _ (PhaseLoops.Decrypt.decrypt_within pc d) (.inr (by decide))
  · exact @keeps_of_within pc _ _ (PhaseLoops.Zero.zero_within pc z) (.inr (by decide))
  · exact @keeps_of_within 0x403a1a _ _ PhaseLoops.Pipe.pipe_within (.inr (by decide))

theorem rep_state : ∀ pc ∈ LibStores.repStorePCs, StateKeeps pc := fun pc m =>
  @keeps_of_q _ pc (LibStores.rep_keeps pc m) ⟨by decide, by decide, .inr (by decide)⟩

/-- The library stores keep the state byte. -/
theorem lib_state : ∀ pc ∈ SlotLoose.libStorePCs, StateKeeps pc := by
  intro pc mem
  have m := List.all_eq_true.mp SlotLoose.lib_in pc mem
  rw [List.contains_iff_mem] at m
  simp only [LibStores.libStorePCs, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @rep_state 0x406704 (by decide)
  · exact @rep_state 0x406709 (by decide)
  · exact @rep_state 0x40670f (by decide)
  · exact @rep_state 0x406807 (by decide)
  · exact @rep_state 0x406813 (by decide)
  · exact @rep_state 0x40681c (by decide)
  · exact @keeps_of_q _ 0x400487 LibStores.cleanup_400487 (.inr (by decide))

/-- Copy of `LibStores.cleanup_40042e`: `movq $0,0x18(%rbp)` at `0x40042e` writes
`[0x451098, 0x4510a0)`, below the state byte. -/
theorem cleanup_state : StateKeeps 0x40042e := by
  intro h s w i u es inv _ _ active at_ step
  have rb := LibStores.rbp_body inv active (by omega) (by omega)
  refine (W400400.write40042e inv active (BitVec.eq_of_toNat_eq at_) step).1 stateAddr ?_
  rintro ⟨j, jlt, e⟩
  have g : gpr64 s 5 = 0x451080 := rb
  rw [g] at e
  have e2 : ((0x451080 : BitVec 64) + 0x18 + BitVec.ofNat 64 j).toNat = 0x451098 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ((0x451080 : BitVec 64) + 0x18).toNat = 0x451098 := by decide
    rw [this]
    omega
  rw [e2] at e
  unfold stateAddr at e
  omega

/-- **StateStep** from the output spill word. -/
theorem stateStep_of_spill_all (spill : SlotCalls.OutputSpill) : StateStep :=
  stateStep_of_spill spill phase_state lib_state cleanup_state failLaneRbx_holds

end ProvableZdr.Gate.Proof.Pid1Entries.State
