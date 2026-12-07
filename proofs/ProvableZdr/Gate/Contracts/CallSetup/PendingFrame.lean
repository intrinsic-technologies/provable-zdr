import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- While a selected PID 1 is awaiting its syscall reply, each other
accepted decision retains that exact task and its addressable memory. -/
theorem pending_nonreply_frame {s u d es task entry} (current : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (other : ∀ answers, d ≠ .reply answers) (step : Engine.step P s d = .next u es) :
    u.external.current = some pid1 ∧ u.external.task? pid1 = some task ∧
      ∀ a, Control.gateByte u a = Control.gateByte s a := by
  cases d with
  | reply ans => exact (other ans rfl).elim
  | run i => rw [VM.engine_run_pending i current found phase] at step; contradiction
  | resume tid ans => rw [VM.engine_resume_pending tid ans current found phase] at step; contradiction
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current current found (.inr ⟨entry,phase⟩)] at step
      cases (Step.Result.next.inj step).1
      exact ⟨current,found,fun _ => rfl⟩
    · rw [VM.engine_schedule_other_pending current found phase eq] at step
      contradiction
  | trigger file answers =>
    rcases VM.engine_trigger_every P s file answers with reject | ⟨_,_,_,_,_,_,_,ran,_⟩
    · rw [reject] at step; contradiction
    · cases (Step.Result.next.inj (step.symm.trans ran)).1
      exact ⟨current,found,fun _ => rfl⟩
  | network id event =>
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    have selected := congrArg (fun k : KernelState => k.external.current) view
    have taskEq :=
      congrArg (fun k : KernelState => k.external.task? pid1) view
    refine ⟨selected.trans current,taskEq.trans found,?_⟩
    intro a
    have byte := congrArg (fun k : KernelState => Control.gateByte k a) view
    exact byte
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    simp only [Engine.step] at step
    split at step
    · contradiction
    · split at step
      · rename_i next got
        cases step
        unfold KernelData.reapExternal at got
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
        obtain ⟨_,_,_,_,rfl⟩ := got
        have lookup : (s.external.reapProcess pid).task? pid1 = some task := by
          change s.external.tasks[pid1]? = some task at found
          unfold KernelData.task?
          simp [KernelData.reapProcess,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,found,phase]
        refine ⟨current,lookup,?_⟩
        intro a
        change Control.gateByte {s with external := s.external.reapProcess pid} a = _
        simp only [Control.gateByte,lookup,found,bind,Option.bind]
        rfl
      · contradiction

/-- The syscall entry and each saved slot persist on the whole accepted
path from issue to the first reply. Other tasks may be present. -/
theorem pending_before_reply {s tail t task entry} (path : DispatcherPath s tail t)
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (first : ∀ e ∈ tail, ∀ answers, e.decision ≠ .reply answers) :
    t.external.current = some pid1 ∧ t.external.task? pid1 = some task ∧
      ∀ f, SlotSaved s f → SlotSaved t f := by
  induction path with
  | nil => exact ⟨current,found,fun _ saved => saved⟩
  | @cons s d u es rest t run _ _ ih =>
    obtain ⟨selected,lookup,bytes⟩ := pending_nonreply_frame current found phase (first _ List.mem_cons_self) run
    obtain ⟨current',found',preserved⟩ := ih selected lookup (fun e mem => first e (List.mem_cons_of_mem _ mem))
    refine ⟨current',found',fun f old => preserved f ?_⟩
    intro j hj
    exact (bytes _).trans (old j hj)

end ProvableZdr.Gate.Proof.CallSetup
