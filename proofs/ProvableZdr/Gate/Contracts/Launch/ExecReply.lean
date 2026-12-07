import ProvableZdr.Gate.Contracts.Launch.ExecReturn

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- The two Linux paths to the selected exec edge. Both use the actual
decision answers. A staged exec has already saved its work in the kernel. -/
inductive ExecHandler (e : Edge) (tid : Tid) (r : Syscalls.Result) : Prop where
  | direct (answers : List Syscalls.Answer) (call : KernelData.PendingSyscall e.before.external tid)
      (decision : e.decision = .reply answers) (saved : e.before.external.pendingSyscall? tid = some call)
      (nr : Engine.syscallNumber call.entry.context = 59#64)
      (ran : Syscalls.execute e.before.external (59#64) (Engine.syscallArguments call.entry.context) answers
        (Engine.cpuInfo P) = .ok r) (entry rsp : Nat) (executes : r.outcome = .executes entry rsp)
  | staged (answers : List Syscalls.Answer) (task : Task)
      (decision : e.decision = .reply answers) (source : e.before.external.task? tid = some task)
      (phase : task.phase = .exec) (ran : Syscalls.runOutcome e.before.external answers
        Syscalls.finishExec (Engine.cpuInfo P) = .ok r)
      (returned : (e.after.external.task? tid).any (·.phase.isUser) = true)

theorem exec_handler_of_edge {e : Edge} {tid : Tid} (observed : executed e tid = true)
    (accepted : Engine.step P e.before e.decision = .next e.after e.events)
    (filter : ∀ c : KernelData.PendingSyscall e.before.external tid,
      e.before.external.pendingSyscall? tid = some c → Engine.seccompVerdict e.before.external c = .allow) :
    ∃ r, ExecHandler e tid r ∧ Engine.completeSyscall P e.before tid r = .next e.after e.events := by
  cases dec : e.decision <;> try { simp [executed,dec,Id.run,pure] at observed }
  rename_i answers
  have current : e.before.external.current = some tid := by
    by_cases h : e.before.external.current = some tid
    · exact h
    simp [executed,dec,h,Id.run,pure,bne_iff_ne] at observed
  rw [dec] at accepted
  cases taskAt : e.before.external.task? tid with
  | none => simp [executed,dec,current,taskAt,Id.run,pure] at observed
  | some task =>
    by_cases stage : task.phase = .exec
    · have noPending : e.before.external.pendingSyscall? tid = none := by
        unfold KernelData.pendingSyscall?
        cases found : e.before.external.taskAt? tid with
        | none => rfl
        | some ref =>
          have same : ref.task = task := by simp [KernelData.TaskAt.task,taskAt]
          simp [current,same,stage,Task.Phase.syscallEntry?]
      have returned : (e.after.external.task? tid).any (·.phase.isUser) = true := by
        simpa [executed,dec,current,taskAt,stage,Id.run,pure] using observed
      simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
        noPending,taskAt,Option.map_some,stage] at accepted
      cases ran : Syscalls.runOutcome e.before.external answers Syscalls.finishExec (Engine.cpuInfo P) with
      | error stop => rw [ran] at accepted; cases stop <;> contradiction
      | ok r => exact ⟨r,.staged answers task dec taskAt stage ran returned,by simpa only [ran] using accepted⟩
    · cases saved : e.before.external.pendingSyscall? tid with
      | none => simp [executed,dec,current,taskAt,stage,saved,Id.run,pure] at observed
      | some call =>
        have nr : Engine.syscallNumber call.entry.context = 59#64 := by
          by_cases wrong : Engine.syscallNumber call.entry.context = 59#64
          · exact wrong
          simp [executed,dec,current,taskAt,stage,saved,wrong,Id.run,pure,bne_iff_ne] at observed
        cases ran : Syscalls.execute e.before.external (59#64) (Engine.syscallArguments call.entry.context)
            answers (Engine.cpuInfo P) with
        | error stop => simp [executed,dec,current,taskAt,stage,saved,nr,ran,Id.run,pure] at observed
        | ok r =>
          have done : Engine.completeSyscall P e.before tid r = .next e.after e.events := by
            simpa only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
              saved,Engine.replySyscall,filter call saved,nr,ran] using accepted
          cases ret : r.outcome <;> simp [executed,dec,current,taskAt,stage,saved,nr,ran,ret,Id.run,pure] at observed
          exact ⟨r,.direct answers call dec saved nr ran _ _ ret,done⟩

end ProvableZdr.Gate.Proof
