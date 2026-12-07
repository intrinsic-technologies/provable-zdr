import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTrapFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

/-- A successful reply to the notifying last task publishes its process status.
Retirement can retain the zombie or reap it, depending on its external parent. -/
theorem soloNotifyEnded {k : KernelData} {tid task proc work ans cpu r}
    (cur : k.current = some tid) (row : k.task? tid = some task)
    (one : k.tasks.toList = [(tid,task)]) (phase : task.phase = .exiting work)
    (stage : work.stage = .notify) (ordinary : task.process ≠ .namespaceInit)
    (group : k.process? task.process = some proc)
    (ran : runOutcome k ans (advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ ∃ status, r.events = [.exit task.process status] := by
  let ctx : Context := ⟨k,ans,[],none,cpu⟩
  let retired := retireExitTask k tid task.process
  have empty := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_empty)
    k tid task row one
  obtain ⟨f,_,lookup⟩ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.ProcessesKept.retire)
    k tid task.process task.process
  have entry : retired.process? task.process = some (f proc) := by rw [lookup,group]; rfl
  obtain ⟨adopted,q,reparent,gone,found,_,_,_⟩ := reparent_last_ordinary retired tid task (f proc)
    {ctx with failedGrowths := some []} empty entry (by simp [ProcessId.requireNotGlobalInit,ordinary])
    (fun bad => (ordinary bad).elim)
  have noThreads : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans gone)
  have advance := runExitNotify_last k adopted tid task q work ans (some []) cpu none cur row phase stage
    reparent noThreads found (by simp [ProcessId.requireNotGlobalInit,ordinary])
  simp only at advance
  rw [finishProcess_last adopted _ q _ _ found gone] at advance
  cases parent : q.parentThread.isSome with
  | true =>
    simp only [parent,ite_true] at advance
    have reject := growingStacks_run_error (Exit.advance work) ctx _ advance (by intro _ _ _ _ h; cases h)
    simp only [runOutcome,advanceExit,ctx] at ran reject
    rw [reject] at ran
    contradiction
  | false =>
    simp only [parent,Bool.false_eq_true,ite_false] at advance
    have completed := growingStacks_run_ok (Exit.advance work) ctx _ _ advance
    simp only [runOutcome,advanceExit,ctx] at ran completed
    rw [completed] at ran
    cases ans <;> cases ran
    exact ⟨rfl,_,rfl⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
