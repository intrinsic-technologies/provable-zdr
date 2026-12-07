import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.UnreadWindow

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- Its monitor has already collected the child by the time a counted read
takes place. The scalar read itself cannot establish a new child. -/
theorem countedGone {pre w z v i q r id bs} (inv : Invariant installed pre z.before w)
    (after : Invariant installed (pre ++ [z]) z.after v) (active : Active pre i q)
    (read : sinkRead? r id z = some bs) : outstandingChild (pre ++ [z]) = none := by
  cases call : z.call with
  | none => simp [sinkRead?,call] at read
  | some c =>
    simp only [sinkRead?,call,Option.bind_eq_bind,Option.bind_some,guard] at read
    split at read <;> try contradiction
    rename_i g
    obtain ⟨⟨⟨who,nr⟩,_⟩,_⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq] using g :
      ((c.tid = pid1 ∧ c.nr = 0) ∧ _) ∧ _)
    simp only [pure,Option.bind_some] at read
    cases file : z.callFile c with
    | none => simp [file] at read
    | some f =>
      rw [file,Option.bind_some] at read
      split at read <;> try contradiction
      rename_i reader
      have eq : (f.target == .pipe id) = true := (by
        simpa only [Bool.and_eq_true] using reader : (f.target == .pipe id) = true ∧ _).1
      have target : f.target = .pipe id := by
        cases kind : f.target with
        | pipe i => rw [kind] at eq; change (i == id) = true at eq; rw [beq_iff_eq.mp eq]
        | _ => rw [kind] at eq; contradiction
      have bytes : returnedBytes z c c.args.arg2 = some bs := read
      cases res : c.result with
      | none => simp [returnedBytes,res] at bytes
      | some n =>
        have nonneg : 0 ≤ n := by
          by_cases yes : 0 ≤ n
          · exact yes
          · simp [returnedBytes,res,yes,guard,failure,Alternative.failure] at bytes
        have valid := after.endpoint.monitor
        rw [KfFields.SinkMonitor.monAt_append] at valid
        have waited := (paidPipeRead active.1 active.2 call who nr file target res nonneg valid).1
        have gone : outstandingChild pre = none := by
          rw [Proof.Launch.outstandingChild_eq_active installed pre inv.endpoint.monitor]
          simp [Proof.Launch.activeChild,active.1,active.2,waited]
        simp [outstandingChild_snoc,gone,childAfter,call,who,nr,res]

/-- Every omitted child turn is either an environment step or PID 1. Once
the child is collected the same conclusion holds for every accepted step. -/
theorem skippedAfterFork {pre z w v i q tid sink fd r}
    (inv : Invariant installed pre z.before w) (after : Invariant installed (pre ++ [z]) z.after v)
    (step : Engine.step P z.before z.decision = .next z.after z.events)
    (active : Active pre i q) (child : q.child = some tid)
    (reader : PipeSlot z.before fd r sink 0) (present : (z.after.external.pipe? sink).isSome = true)
    (skip : outstandingChild pre = none ∨ childSelected tid z = false) (no : sinkRead? r sink z = none) :
    Llama2c.pipeBytes z.after sink = Llama2c.pipeBytes z.before sink := by
  cases actor : z.actor with
  | none => exact FrameProofs.actorless_sink _ _ actor step
  | some a =>
    by_cases pid : a = pid1
    · exact parentNoSinkRead inv after step active child reader present (pid ▸ actor) no
    have pick : childSelected a z = true := FrameProofs.own_actor_selected z a actor
    obtain ⟨t,atT⟩ := selectedTask inv step pick
    have mem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some atT)
    have owned := (inv.endpoint.refined.lifetime.domain.task a mem).resolve_left pid
    rcases skip with gone | omitted
    · simp [gone] at owned
    · rw [Proof.Launch.outstandingChild_eq_active installed pre inv.endpoint.monitor] at owned
      simp only [Proof.Launch.activeChild,active.1,Option.bind_some,active.2,child] at owned
      split at owned <;> try contradiction
      cases Option.some.inj owned
      simp [pick] at omitted

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
