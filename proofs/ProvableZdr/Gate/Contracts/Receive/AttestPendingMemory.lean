import ProvableZdr.Gate.Contracts.Wire.AttestEncoderSpan
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup
open ProvableZdr.Gate.Contracts.Wire

private theorem pending_tables {s u d es task entry} (cur : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (wait : ∀ a, d ≠ .reply a) (step : Engine.step P s d = .next u es) :
    u.external.spaces = s.external.spaces ∧ u.external.backing = s.external.backing := by
  cases d with
  | reply a => exact (wait a rfl).elim
  | run i => rw [VM.engine_run_pending i cur found phase] at step; contradiction
  | resume t a => rw [VM.engine_resume_pending t a cur found phase] at step; contradiction
  | schedule t =>
    by_cases eq : t = pid1
    · subst t
      rw [VM.engine_schedule_current cur found (.inr ⟨entry,phase⟩)] at step
      cases (Step.Result.next.inj step).1
      exact ⟨rfl,rfl⟩
    · rw [VM.engine_schedule_other_pending cur found phase eq] at step
      contradiction
  | trigger fd a =>
    rcases VM.engine_trigger_every P s fd a with bad | ⟨_,_,_,_,_,_,_,ran,_⟩
    · rw [bad] at step; contradiction
    · cases (Step.Result.next.inj (step.symm.trans ran)).1
      exact ⟨rfl,rfl⟩
  | network id event =>
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    exact ⟨congrArg (a₁ := (EngineProjection.engineSocketView u).machine)
      (a₂ := (EngineProjection.engineSocketView s).machine) (fun k : KernelState => k.external.spaces) view,
      congrArg (a₁ := (EngineProjection.engineSocketView u).machine)
        (a₂ := (EngineProjection.engineSocketView s).machine) (fun k : KernelState => k.external.backing) view⟩
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    simp only [Engine.step] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i k got
    cases step
    unfold KernelData.reapExternal at got
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
    obtain ⟨_,_,_,_,rfl⟩ := got
    exact ⟨rfl,rfl⟩

/-- A pending ioctl cannot change tasks or address spaces before its first
reply. The task lookup is for PID 1, so the same address space supplies
both endpoint reads of the raw header. -/
theorem attest_pending_memory {s tail t task entry} (path : DispatcherPath s tail t)
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (wait : ∀ e ∈ tail, ∀ a, e.decision ≠ .reply a) :
    t.external.task? pid1 = some task ∧ t.external.spaces = s.external.spaces ∧
    t.external.backing = s.external.backing ∧
    ∀ (h : List Edge) (base count : Nat), AttestUnwritten base count h s (h ++ tail) t := by
  induction path with
  | nil => exact ⟨found,rfl,rfl,fun h base count => by simpa using
      (AttestUnwritten.nil (h := h) (base := base) (count := count))⟩
  | @cons a d b es rest t step _ _ ih =>
    let e : Edge := ⟨a,d,b,es⟩
    have off := wait e List.mem_cons_self
    obtain ⟨current,lookup,_⟩ := pending_nonreply_frame cur found phase off step
    obtain ⟨spaces,back⟩ := pending_tables cur found phase off step
    obtain ⟨taskAt,vm,store,kept⟩ := ih current lookup (fun x mem => wait x (List.mem_cons_of_mem e mem))
    refine ⟨taskAt,vm.trans spaces,store.trans back,?_⟩
    intro h base count
    have one : AttestUnwritten base count h a (h ++ [e]) b :=
      .tables rfl (by change (b.external.task? pid1).map Task.space = _; rw [lookup,found]) spaces back
    simpa [e] using one.append (kept (h ++ [e]) base count)

end ProvableZdr.Gate.Proof.Receive
