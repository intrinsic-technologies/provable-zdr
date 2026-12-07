import ProvableZdr.Gate.Contracts.Receive.LoadSession
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherBackward
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherEntryTrace

/-! `LoadDispatchArrival` from the protected dispatcher guard (MOV .. JA), its
protected LOAD tag check (CMP, JNE), its indexed-jump origin lemma, and one named residual:
every non-idle arrival at LOAD's phase target 0x401dc5 is a run of one of the five measured
bounded indexed jumps (`boundedIndexedRun`). -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- Residual premise: a non-idle arrival at 0x401dc5 is a bounded indexed jump. -/
def LoadArrivalBounded : Prop :=
  ∀ {pre : List Edge} {e : Edge} {cursor : Cursor}, Invariant installed pre e.before cursor →
    Engine.step P e.before e.decision = .next e.after e.events →
    parentAt e.after 0x401dc5 → ¬ (parentInstruction e = none ∧ parentAt e.before 0x401dc5) →
    boundedIndexedRun e

private theorem guard_pcs : ∀ j : Fin 5, dispatcherGuardPath.pc j.val = loadDispatchPath.pc j.val := by
  decide +kernel

private theorem tag_pcs : ∀ j : Fin 3, loadTagPath.pc j.val = loadDispatchPath.pc (5 + j.val) := by
  decide +kernel

theorem load_dispatch_arrival_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w)
    (bounded : ∀ {pre : List Edge} {e : Edge} {post : List Edge} {cursor : Cursor}, h = pre ++ e :: post →
      Invariant installed pre e.before cursor → Engine.step P e.before e.decision = .next e.after e.events →
      parentAt e.after 0x401dc5 → ¬ (parentInstruction e = none ∧ parentAt e.before 0x401dc5) →
      boundedIndexedRun e) :
    ¬ ExceptionalIncoming h loadDispatchPath := by
  intro bad
  obtain ⟨pre,e,post,cursor,split,source,⟨j,hj⟩,atPC,wrong⟩ := bad
  change j < 7 at hj
  by_cases low : j < 4
  · apply dispatcher_guard_incoming_on transfers inv
    refine ⟨pre,e,post,cursor,split,source,⟨j,low⟩,?_,?_⟩
    · rw [guard_pcs ⟨j+1,by omega⟩]; exact atPC
    · intro arrival
      apply wrong
      unfold InstructionPath.arrival at arrival ⊢
      rwa [guard_pcs ⟨j,by omega⟩, guard_pcs ⟨j+1,by omega⟩] at arrival
  by_cases high : 5 ≤ j
  · apply load_tag_incoming_on transfers inv
    refine ⟨pre,e,post,cursor,split,source,⟨j-5,by change j - 5 < 2; omega⟩,?_,?_⟩
    · rw [tag_pcs ⟨j-5+1,by omega⟩, show 5 + (j-5+1) = j+1 by omega]; exact atPC
    · intro arrival
      apply wrong
      unfold InstructionPath.arrival at arrival ⊢
      rwa [tag_pcs ⟨j-5,by omega⟩, tag_pcs ⟨j-5+1,by omega⟩, show 5 + (j-5) = j by omega,
        show 5 + (j-5+1) = j+1 by omega] at arrival
  -- The indexed JMP into LOAD's arm.
  have four : j = 4 := by omega
  subst four
  have step : Engine.step P e.before e.decision = .next e.after e.events := by
    rw [split] at inv; exact (last_segment inv.reached).1
  change parentAt e.after 0x401dc5 at atPC
  have notIdle : ¬ (parentInstruction e = none ∧ parentAt e.before 0x401dc5) :=
    fun idle => wrong (.inl idle)
  obtain ⟨i,jt,choice,active,ip,bound⟩ := bounded split source step atPC notIdle
  rw [choice] at step
  have arrived := indexed_jump_parent_pc source active jt ip step atPC
  obtain ⟨load,_⟩ := indexed_jump_origin source active jt ip bound step
  obtain ⟨atJump,_⟩ := load arrived
  apply wrong
  refine .inr ⟨?_,⟨_,Control.activeContext active.1 active.2,atJump⟩⟩
  simp [parentInstruction,loadDispatchPath,choice,active.1,active.2,atJump]

theorem load_dispatch_arrival (coverage : GateTransferCoverage) (bounded : LoadArrivalBounded) :
    LoadDispatchArrival :=
  fun inv => load_dispatch_arrival_on (coverage.prior inv) inv (fun _ source step atPC notIdle => bounded source step atPC notIdle)

end ProvableZdr.Gate.Proof.Receive
