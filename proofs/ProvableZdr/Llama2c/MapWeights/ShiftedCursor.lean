import ProvableZdr.Llama2c.MapWeights.Locality
import ProvableZdr.Llama2c.MapWeights.OrdinaryCursor
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeferredExpiry

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Img Mallocng.ScratchDepth.Interior

/-- The native mapper instruction still reaches its successor on the physical
    run decision after any finite sequence of accepted timer expiries. -/
theorem mapperShiftedRun {l ds p ns x source actual target}
    (prior : MapperPops l ds p ns) (closed : heapCallsClosed l p)
    (live : (Ladder.trace Spec.P l.initial p).ending = .exhausted)
    (state : atPrefix l p = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid actual) (fn : actual.fn = "memory_map_weights")
    (shift : Shifted source actual) (step : source.step image = .next target) (i : _) :
    ∃ y next, let finish := p ++ [.run i]
      (Ladder.trace Spec.P l.initial finish).ending = .exhausted ∧
      atPrefix l finish = y.machine ∧ Agrees instrs.lifting y ∧ Running y l.tid next ∧
      Shifted target next ∧ MapperPops l ds finish ns ∧ heapCallsClosed l finish := by
  have loc := Locality.cursor (running_relation ag run).boundary fn
  have original : ExpiryLocal image.code source.cursor.body := by
    obtain ⟨_,_,rfl⟩ := shift
    exact loc
  obtain ⟨next,go,shifted⟩ := shift.next original step
  obtain ⟨y,physical,running,agrees⟩ := instrs.run_step go ag run i
  obtain ⟨paid,shut,_⟩ := mapperOrdinaryStep (.run i) prior closed state ag run fn
  have accepted := (step_next physical).1
  rw [←state] at accepted
  obtain ⟨ex,at_⟩ := rowPrefixNext live accepted
  exact ⟨y,next,ex,at_,agrees,running,shifted,paid,shut⟩

/-- An accepted timer decision leaves the native cursor in place, extends
    the exact physical prefix, and strictly decreases its expiry allowance. -/
theorem mapperShiftedTrigger {l ds p ns x y source actual file answers}
    (prior : MapperPops l ds p ns) (closed : heapCallsClosed l p)
    (live : (Ladder.trace Spec.P l.initial p).ending = .exhausted)
    (state : atPrefix l p = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid actual) (fn : actual.fn = "memory_map_weights")
    (shift : Shifted source actual)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    ∃ next, let finish := p ++ [.trigger file answers]
      (Ladder.trace Spec.P l.initial finish).ending = .exhausted ∧
      atPrefix l finish = y.machine ∧ Agrees instrs.lifting y ∧ Running y l.tid next ∧
      Shifted source next ∧ MapperPops l ds finish ns ∧ heapCallsClosed l finish ∧
      armedCount y.machine.external + 1 = armedCount x.machine.external := by
  rcases ag.trigger_every file answers with reject | ⟨op,st,dl,tm,found,target,armed,fired,decrease⟩
  · rw [reject] at go
    contradiction
  rw [go] at fired
  cases fired
  have store := (running_relation ag run).store
  have shifted := shift.afterTimer tm (by rw [store]; exact found) target armed
  rw [store] at shifted
  have accepted := (step_next go).1
  rw [←state] at accepted
  obtain ⟨ex,at_⟩ := rowPrefixNext live accepted
  obtain ⟨paid,shut,_⟩ := mapperOrdinaryStep (.trigger file answers) prior closed state ag run fn
  exact ⟨_,ex,at_,ag.expired _ _ _ _,run.expired _ _ _ _,shifted,paid,shut,decrease⟩

/-- Every accepted schedule at the mapper keeps its running thread and store.
    This also accounts for repeated schedules at the same instruction. -/
theorem mapperSchedule {l ds p ns x y actual tid}
    (prior : MapperPops l ds p ns) (closed : heapCallsClosed l p)
    (live : (Ladder.trace Spec.P l.initial p).ending = .exhausted)
    (state : atPrefix l p = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid actual) (fn : actual.fn = "memory_map_weights")
    (only : OnlyTask x.machine l.tid)
    (go : (linuxUserVM image instrs.knows).step x (.schedule tid) = .next y []) :
    let finish := p ++ [.schedule tid]
    (Ladder.trace Spec.P l.initial finish).ending = .exhausted ∧
      atPrefix l finish = y.machine ∧ Agrees instrs.lifting y ∧ Running y l.tid actual ∧
      y.machine = x.machine ∧ MapperPops l ds finish ns ∧ heapCallsClosed l finish := by
  have same : tid = l.tid := by
    cases found : x.machine.external.task? tid with
    | some t => exact only tid t found
    | none =>
      have rejected := engine_schedule_absent (p := LinuxUser.Machine.Profile.platform) (s := x.machine) found
      have stop : (linuxUserVM image instrs.knows).step x (.schedule tid) = .reject := step_reject.mpr rejected
      rw [stop] at go
      contradiction
  subst tid
  obtain ⟨task,hit,user⟩ := run.user
  have sched := ag.schedule_current run.current hit (.inl user)
  rw [sched] at go
  cases go
  have accepted := (step_next sched).1
  rw [←state] at accepted
  obtain ⟨ex,at_⟩ := rowPrefixNext live accepted
  obtain ⟨paid,shut,_⟩ := mapperOrdinaryStep (.schedule l.tid) prior closed state ag run fn
  exact ⟨ex,at_.trans state,ag,run,rfl,paid,shut⟩

end ProvableZdr.Llama2c.MapWeights
