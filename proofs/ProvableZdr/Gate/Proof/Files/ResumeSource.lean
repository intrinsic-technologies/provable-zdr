import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Proof.Files.OpenExecution
import ProvableZdr.Gate.Proof.Files.Caller

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Sink

/-- A successful resume packet read the source task and its saved wait before
choosing the wait handler. The blocked task cannot be the current task. -/
private theorem resume_entry {ctx mid : Context} {tid v}
    (step : (resumeStep tid).run ctx = .ok (v,mid)) :
    ∃ t entry wait, ctx.kernel.task? tid = some t ∧ t.phase = .blocked entry wait ∧ ctx.kernel.current ≠ some tid := by
  cases lookup : ctx.kernel.task? tid with
  | none =>
    simp [resumeStep,lookup,pure,Except.pure,StateT.run,bind,StateT.bind,Except.bind,get,getThe,MonadStateOf.get,StateT.get,
      throw,throwThe,MonadExceptOf.throw,StateT.lift] at step
  | some t =>
    refine ⟨t,?_⟩
    cases phase : t.phase <;> try (solve | simp [resumeStep,lookup,phase,pure,Except.pure,StateT.run,bind,StateT.bind,Except.bind,get,getThe,
      MonadStateOf.get,StateT.get,throw,throwThe,MonadExceptOf.throw,StateT.lift] at step)
    case blocked entry reason =>
      refine ⟨entry,reason,rfl,rfl,?_⟩
      intro current
      simp [resumeStep,lookup,phase,current,pure,Except.pure,StateT.run,bind,StateT.bind,Except.bind,get,getThe,
        MonadStateOf.get,StateT.get,throw,throwThe,MonadExceptOf.throw,StateT.lift] at step

/-- Recover the saved reason, task and scheduler selection from the archived
source of any accepted resume, even if the syscall runner retried after growth. -/
theorem resumed_blocked_task {s u : KernelState} {tid answers events}
    (step : Engine.step P s (.resume tid answers) = .next u events) :
    ∃ t entry wait, s.external.task? tid = some t ∧ t.phase = .blocked entry wait ∧ s.external.current ≠ some tid := by
  obtain ⟨result,accepted,_⟩ := resume_run_result step
  let origin (k : KernelData) := k.tasks = s.external.tasks ∧ k.current = s.external.current
  let saved := ∃ t entry wait, s.external.task? tid = some t ∧ t.phase = .blocked entry wait ∧ s.external.current ≠ some tid
  apply run_result_kernel (R := fun _ => saved) _ _ accepted
  intro ctx v last source ran
  apply growing_stacks_preserves _ origin (fun _ => saved) _ _ (source.symm ▸ And.intro rfl rfl) ran
  · intro state n after start finish
    unfold withDriverReleaseOnCompletion at finish
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at finish
    cases found : state.kernel.task? tid with
    | none => rw [found] at finish; contradiction
    | some task =>
      simp only [found,StateT.run_bind] at finish
      cases body : (resumeStep tid).run state with
      | error why => rw [body] at finish; contradiction
      | ok pair =>
        obtain ⟨val,mid⟩ := pair
        obtain ⟨t,entry,reason,task,blocked,idle⟩ := resume_entry body
        exact ⟨t,entry,reason,by simpa only [KernelData.task?,start.1] using task,blocked,start.2 ▸ idle⟩
  · intro k id page count perms kind h
    unfold StackGrowth.grow
    split <;> exact h

/-- Link the resume observation to the source wait and all saved argument registers. -/
theorem resumed_call_entry {s u : KernelState} {tid answers events}
    (step : Engine.step P s (.resume tid answers) = .next u events) :
    ∃ c t entry wait, (Edge.mk s (.resume tid answers) u events).call = some c ∧
      s.external.task? tid = some t ∧ t.phase = .blocked entry wait ∧ c.tid = tid ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧ c.args = Engine.syscallArguments entry.context := by
  obtain ⟨t,entry,wait,found,phase,_⟩ := resumed_blocked_task step
  simp only [Edge.call,found,phase,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  exact ⟨_,t,entry,wait,rfl,rfl,phase,rfl,rfl,rfl⟩

/-- An accepted resume always has an observed call belonging to the resumed TID. -/
theorem resumed_call {s u : KernelState} {tid answers events}
    (step : Engine.step P s (.resume tid answers) = .next u events) :
    ∃ c, (Edge.mk s (.resume tid answers) u events).call = some c ∧ c.tid = tid := by
  obtain ⟨c,_,_,_,observed,_,_,owner,_,_⟩ := resumed_call_entry step
  exact ⟨c,observed,owner⟩

end ProvableZdr.Gate.Proof.Files
