import ProvableZdr.Mallocng.ScratchDepth.Interior.InvocationBound

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

def ScheduleOrExpiry : Decision → Prop
  | .schedule _ | .trigger _ _ => True
  | _ => False

private theorem entry_le_now {l entry start stack now x}
    (inside : AllocatorInterior l instrs entry start stack now x) : entry.length ≤ now.length := by
  induction inside with
  | entryState _ _ => exact Nat.le_refl _
  | step _ _ _ ih => simp only [List.length_append,List.length_singleton]; omega

/-- Before its first instruction, any sequence of accepted schedules and
    timer expiries preserves the wrapper's original physical PC and cursor.
    The cursor reads the final machine's actual store. -/
theorem wrapperBeforeRun {l entry start stack now x t}
    (inside : AllocatorInterior l instrs entry start stack now x) (ag : Agrees instrs.lifting start)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (idle : ∀ d ∈ now.drop entry.length, ScheduleOrExpiry d) :
    x.machine.RIP = start.machine.RIP ∧ Running x l.tid (t.withStore x.machine.external) := by
  suffices ∀ {p z}, (path : AllocatorInterior l instrs entry start stack p z) →
      (∀ d ∈ p.drop entry.length, ScheduleOrExpiry d) →
      z.machine.RIP = start.machine.RIP ∧ Running z l.tid (t.withStore z.machine.external) ∧
      Agrees instrs.lifting z ∧ OnlyTask z.machine l.tid by
    obtain ⟨pc,r,_,_⟩ := this inside idle
    exact ⟨pc,r⟩
  intro p z path
  induction path with
  | entryState _ _ =>
    intro _
    exact ⟨rfl,by simpa only [Thread.withStore_eq_self (running_relation ag run).store] using run,ag,only⟩
  | @step p x y d prior _ go ih =>
    intro all_
    rw [List.drop_append_of_le_length (entry_le_now prior)] at all_
    obtain ⟨pc,r,a,one⟩ := ih (fun u mem => all_ u (List.mem_append_left _ mem))
    have latest := all_ d (List.mem_append_right _ (List.mem_cons_self ..))
    cases d with
    | schedule chosen =>
      obtain ⟨task,found,user⟩ := r.user
      by_cases chosenTid : chosen = l.tid
      · subst chosen
        rw [a.schedule_current r.current found (.inl user)] at go; cases go
        exact ⟨pc,r,a,one⟩
      · have absent : x.machine.external.task? chosen = none := by
          cases lookup : x.machine.external.task? chosen with
          | none => rfl
          | some t => exact (chosenTid (one _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | trigger f inputs =>
      rcases a.trigger_every f inputs with reject | ⟨_,st,dl,tm,_,_,_,fired,_⟩
      · rw [reject] at go; contradiction
      rw [fired] at go; cases go
      exact ⟨pc,r.expired f st dl tm,a.expired f st dl tm,onlyTask_expiredKernel one f st dl tm⟩
    | run _ | reply _ | resume _ _ | reapExternal _ | network _ _ | externalPipeEnd _ =>
      exact False.elim latest

end ProvableZdr.Mallocng.ScratchDepth.Interior
