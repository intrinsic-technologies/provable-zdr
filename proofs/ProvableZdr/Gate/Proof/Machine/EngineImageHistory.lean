import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Spec.Gate.Projection

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser

/-- A non-init task with the engine image is the child named by the fork/wait history. -/
theorem outstanding_of_image {h s w tid} (before : Invariant installed h s w)
    (child : tid ≠ pid1) (engine : childExecutable s tid = some 4) : outstandingChild h = some tid := by
  obtain ⟨task,atTask⟩ : ∃ task, s.external.task? tid = some task := by
    cases found : s.external.task? tid with
    | none => simp [childExecutable,found] at engine
    | some task => exact ⟨task,rfl⟩
  have member : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some atTask)
  exact ((before.endpoint.refined.lifetime.domain.task tid member).resolve_left child).symm

private theorem append_step {start middle : KernelState} {edges e}
    (path : AdmittedEdges start edges middle) (src : e.before = middle)
    (step : Engine.step P middle e.decision = .next e.after e.events) :
    AdmittedEdges start (edges ++ [e]) e.after := by
  induction edges generalizing start with
  | nil => cases path; exact ⟨src,step,rfl⟩
  | cons first tail ih =>
    obtain ⟨eq,accepted,rest⟩ := path
    exact ⟨eq,accepted,ih rest⟩

/-- Look back from the selected engine to the latest transition that installed
its current executable. Every edge since that transition ran with the same
child image present on both sides, even while PID 1 was selected. -/
theorem engine_image_cut {h s tid} (reach : Reached installed h s)
    (child : tid ≠ pid1) (engine : childExecutable s tid = some 4) :
    ∃ front edge tail, h = front ++ edge :: tail ∧ Reached installed front edge.before ∧
      Engine.step P edge.before edge.decision = .next edge.after edge.events ∧
      childExecutable edge.before tid ≠ some 4 ∧ childExecutable edge.after tid = some 4 ∧
      AdmittedEdges edge.after tail s ∧
      ∀ later ∈ tail, childExecutable later.before tid = some 4 ∧ childExecutable later.after tid = some 4 := by
  induction reach with
  | @boot b s ok loaded =>
    have domain := ProcessDomain.boot loaded
    cases found : s.external.task? tid with
    | none => simp [childExecutable,found] at engine
    | some t =>
      have mem : tid ∈ s.external.tasks :=
        Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
      rcases domain.task tid mem with eq | impossible
      · exact (child eq).elim
      · cases impossible
  | @snoc hist before d after es previous step ih =>
    let next : Edge := ⟨before,d,after,es⟩
    by_cases old : childExecutable before tid = some 4
    · obtain ⟨front,e,tail,cut,atSource,accepted,changed,now,path,kept⟩ := ih old
      exact ⟨front,e,tail ++ [next],by simp [cut,next],atSource,accepted,changed,now,
        append_step path rfl step,fun later mem => by
          rcases List.mem_append.mp mem with mem | mem
          · exact kept later mem
          · obtain rfl := List.mem_singleton.mp mem
            exact ⟨old,engine⟩⟩
    · exact ⟨hist,next,[],rfl,previous,step,old,engine,rfl,by simp⟩

end ProvableZdr.Gate.Proof.ChildFds
