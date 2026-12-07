import ProvableZdr.Gate.Proof.Files.FileReturnView
import ProvableZdr.Gate.Contracts.Sink.Sleep

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Time
open WriteActions.KernelKeeps

namespace ClockReturn

private abbrev From (k : KernelData) {α} (act : SysM α) :=
  WriteActions.KernelKeeps (fun u => fileReturnView u = fileReturnView k) act

private theorem update (k : KernelData) (f : KernelData → KernelData)
    (frame : ∀ s, fileReturnView (f s) = fileReturnView s) : From k (modifyKernel f) := by
  rintro ctx _ _ prior ⟨⟩
  exact (frame ctx.kernel).trans prior

private theorem inspect {k α} (f : Context → SysM α)
    (rest : ∀ ctx, fileReturnView ctx.kernel = fileReturnView k → From k (f ctx)) :
    From k (get >>= f) := by
  intro ctx last val prior ran
  exact rest ctx prior prior (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using ran)

private theorem put {k u : KernelData} (frame : fileReturnView u = fileReturnView k) :
    From k (setKernel u) := by rintro _ _ _ _ ⟨⟩; exact frame

local macro "clock_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact task
  | with_reducible exact process
  | with_reducible exact current
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem write_bytes (k : KernelData) (addr bytes full) : From k (writeUserBytes addr bytes full) := by
  have space : From k getAddressSpace := by unfold getAddressSpace; repeat' clock_step
  have shortFault (n m) : From k (checkShortCopyFault n m) := by unfold checkShortCopyFault; repeat' clock_step
  have counted (n) : From k (writeUserBytesWithCount addr bytes n full) := by
    unfold writeUserBytesWithCount writeUserBytesEnd
    repeat' first
      | (apply put; exact (fileReturnView_copy (by assumption)).trans (by assumption))
      | with_reducible apply shortFault
      | with_reducible exact space
      | with_reducible apply access
      | (with_reducible refine inspect _ (fun _ saved => ?_))
      | clock_step
  unfold writeUserBytes
  repeat' first | with_reducible apply counted | clock_step

private theorem read_time (k : KernelData) (clock) : From k (readTime clock) := by
  intro ctx last value prior ran
  obtain ⟨ts,same⟩ := Contracts.Sink.read_time_kernel ran
  rw [same]
  exact prior

/-- lean-x86: a clock reading is `Choice.read`, an optional leading `EINVAL` answer, then
`readTime`. -/
private theorem choice (k : KernelData) (clock) : From k (ClockGettime.Choice.read clock) := by
  have discardAnswer : From k (discard readAnswer : SysM PUnit) := by
    rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
    cases answers <;> cases ran; exact prior
  unfold ClockGettime.Choice.read readLeadingError?
  repeat' first
    | with_reducible apply read_time
    | with_reducible exact peekError
    | exact discardAnswer
    | clock_step

private theorem read_clock (k : KernelData) (id) :
    From k ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
  repeat' clock_step

theorem current_task (k : KernelData) (f : Task → Task)
    (stable : ∀ t, ((f t).rseq,(f t).signalPending) = (t.rseq,t.signalPending)) :
    From k (modifyCurrentTask f) := by
  intro ctx last value before ran
  cases sel : ctx.kernel.current with
  | none => simp [modifyCurrentTask,getCurrent,sel,StateT.run_bind,StateT.run_get] at ran; cases ran
  | some tid =>
    cases found : ctx.kernel.task? tid with
    | none =>
      simp [modifyCurrentTask,getCurrent,getCurrentTask,KernelData.currentTask?,sel,found,StateT.run_bind,StateT.run_get] at ran
      cases ran
    | some t =>
      have selected : getCurrent.run ctx = .ok (tid,ctx) := by
        simp only [getCurrent,StateT.run_bind,StateT.run_get,pure_bind,sel]; rfl
      have src : ctx.kernel.currentTask? = some t := by simp [KernelData.currentTask?,sel,found]
      have taskAt : getCurrentTask.run ctx = .ok (t,ctx) := by
        simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,src]; rfl
      have changed : (modifyCurrentTask f).run ctx = .ok ((),{ctx with kernel := ctx.kernel.setTask tid (f t)}) := by
        simp only [modifyCurrentTask,StateT.run_bind,selected]
        change (getCurrentTask.run ctx >>= fun p => (modifyKernel fun u => u.setTask tid (f p.1)).run p.2) = _
        rw [taskAt]
        rfl
      cases ran.symm.trans changed
      apply Eq.trans _ before
      unfold fileReturnView
      rw [task?_setTask]
      split
      · subst tid
        rw [found]
        simp only [Option.map_some,stable]
        rfl
      · rfl

private theorem body (k : KernelData) (args) : From k (ClockGettime.execute args) := by
  unfold ClockGettime.execute
  repeat' first
    | with_reducible apply read_time
    | with_reducible apply read_clock
    | with_reducible apply choice
    | with_reducible apply write_bytes
    | (apply current_task; intro; rfl)
    | (apply update; intro; apply fileReturnView_modifyProcess; intro; rfl)
    | clock_step

/-- Even process and thread CPU clocks preserve PID 1's dispositions and rseq
registration. Stack growth, short timespec copies and driver release are included. -/
theorem dispatch {k raw answers cpu result}
    (done_ : Syscalls.execute k 228 raw answers cpu = .ok result) :
    fileReturnView result.kernel = fileReturnView k ∧ ∃ v, result.outcome = .returns v := by
  have which : catalog.lookup 228 = some (Handler.returning fun a =>
    growingStacks (ClockGettime.execute (ClockGettime.Arguments.decode a))) := rfl
  obtain ⟨v,last,space,post,ran,ret,sweep,final⟩ := dispatch_return which done_
  have view := fileReturnView_growing _ (fun accepted => body _ _ rfl accepted) ran
  rw [final]
  exact ⟨(fileReturnView_tables (driver_tasks sweep) (driver_processes sweep)).trans view,v,ret⟩

end ClockReturn

end ProvableZdr.Gate.Proof.Files
