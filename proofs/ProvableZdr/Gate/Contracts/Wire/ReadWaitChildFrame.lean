import ProvableZdr.Gate.Contracts.Wire.ReadWaitFrame

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs

/-- An accepted reply or resume for another task belongs to the outstanding
child. Its frame on the hidden parent retains the exact blocked wait. -/
theorem read_wait_child_call {h s w d u es task entry wait}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : (∃ a, d = .reply a ∧ s.external.current ≠ some pid1) ∨
      (∃ id a, d = .resume id a ∧ id ≠ pid1))
    (step : Engine.step P s d = .next u es)
    (found : u.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (peer : outstandingChild h ≠ none → Control.scrubContext s = none →
      ((∃ a id, d = .reply a ∧ s.external.current = some id ∧ id ≠ pid1) ∨
        (∃ id a, d = .resume id a ∧ id ≠ pid1)) →
      ∀ old, s.external.task? pid1 = some old → ∃ new, u.external.task? pid1 = some new ∧ new.phase = old.phase) :
    ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
  have child {id} (present : id ∈ s.external.tasks) (away : id ≠ pid1) : outstandingChild h ≠ none := by
    have same := (inv.endpoint.refined.lifetime.domain.task id present).resolve_left away
    intro empty
    rw [empty] at same
    contradiction
  have source : outstandingChild h ≠ none ∧ Coverage.CtxFrame s u ∧
      ((∃ a id, d = .reply a ∧ s.external.current = some id ∧ id ≠ pid1) ∨
        (∃ id a, d = .resume id a ∧ id ≠ pid1)) := by
    rcases other with ⟨a,rfl,away⟩ | ⟨id,a,rfl,away⟩
    · obtain ⟨_,facts⟩ := mi.procs
      cases cur : s.external.current with
      | none =>
        simp [Engine.step,cur,facts.noNotification] at step
      | some id =>
        have present : id ∈ s.external.tasks := by
          have valid := facts.tasks
          simp only [KernelData.tasksValid,Bool.and_eq_true] at valid
          simpa [cur] using valid.1.1.1.1
        have neq : id ≠ pid1 := fun eq => away (eq ▸ cur)
        exact ⟨child present neq,Pid1Phase.reply inv mi step,.inl ⟨a,id,rfl,rfl,neq⟩⟩
    · cases lookup : s.external.task? id with
      | none =>
        rw [VM.engine_resume_notBlocked id a (fun t atId => by rw [lookup] at atId; contradiction)] at step
        contradiction
      | some t =>
        have present : id ∈ s.external.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr
          (show (s.external.task? id).isSome = true by rw [lookup]; rfl)
        exact ⟨child present away,Pid1Phase.resume inv mi step,.inr ⟨id,a,rfl,away⟩⟩
  obtain ⟨old,lookup,held⟩ := carried_before_block source.2.1 found blocked
  have hidden : Control.scrubContext s = none := by
    rcases held with phase | ⟨prior,phase⟩ | ⟨code,phase⟩ <;> simp [Control.scrubContext,lookup,phase]
  obtain ⟨new,atNew,kept⟩ := peer source.1 hidden source.2.2 old lookup
  cases Option.some.inj (atNew.symm.trans found)
  exact ⟨old,lookup,kept.symm.trans blocked⟩

end ProvableZdr.Gate.Contracts.Wire
