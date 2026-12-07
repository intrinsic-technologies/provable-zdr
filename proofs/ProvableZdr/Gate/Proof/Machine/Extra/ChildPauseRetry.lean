import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPark
import ProvableZdr.Gate.Proof.Machine.ProcessResume

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls TwoProcessFrame

/-- An accepted retry of pause consumes no answers. Its only effect is
to interrupt the saved syscall on its owner while preserving CPU selection. -/
theorem pause_retry_kernel {k : KernelData} {tid t entry answers cpu r} (noKvm : VM.NoKvm k)
    (found : k.task? tid = some t) (blocked : t.phase = .blocked entry .pause) (off : k.current ≠ some tid)
    (run : Syscalls.run k answers (resume tid) cpu = .ok r) :
    answers = [] ∧ t.signalPending = true ∧ r.kernel = afterSleepInterrupt k tid t entry ∧ r.events = [] := by
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  let final := afterSleepInterrupt k tid t entry
  let done_ := {t with phase := Task.Phase.interrupted entry .ERESTARTNOHAND}
  have updated : final.task? tid = some done_ := by
    change (KernelData.setTask _ tid _).task? tid = _
    simp [task?_setTask,done_]
  have raw := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessResume ProvableZdr.Gate.Proof.Procs.pause_step)
    (ctx := ctx) found blocked off
  cases sig : t.signalPending with
  | false =>
    have failed : (withDriverReleaseOnCompletion tid (resumeStep tid)).run ctx = .error (.input .invalid) := by
      have body : resumeStep tid ⟨k,answers,[],some [],cpu⟩ = .error (.input .invalid) := by
        rw [sig] at raw
        change resumeStep tid ctx = .error (.input .invalid) at raw
        exact raw
      simp [withDriverReleaseOnCompletion,ctx,found,StateT.run,bind,StateT.bind,get,getThe,
        MonadStateOf.get,StateT.get,body,Except.bind,pure,Except.pure]
    have outer := VM.growingStacks_run_error _ ⟨k,answers,[],none,cpu⟩ _ failed (by intro _ _ _ _ h; cases h)
    have action : resume tid ⟨k,answers,[],none,cpu⟩ = .error (.input .invalid) := outer
    simp [Syscalls.run,runOutcome,StateT.run,Functor.map,StateT.map,action,bind,Except.bind] at run
  | true =>
    let last : Context := {ctx with kernel := final}
    have inside : resumeStep tid ⟨k,answers,[],some [],cpu⟩ = .ok (0,last) := by
      rw [sig] at raw
      change resumeStep tid ctx = .ok (0,last) at raw
      exact raw
    have clean : VM.NoKvm final := ⟨noKvm.files,noKvm.vms⟩
    have release := VM.releaseUnheld_run_of_allKvmReferenced t.space last clean.allKvmReferenced
    have full : (withDriverReleaseOnCompletion tid (resumeStep tid)).run ctx = .ok (0,last) := by
      simp [withDriverReleaseOnCompletion,ctx,found,inside,show last.kernel = final from rfl,updated,
        Driver.releaseUnheld,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,Except.bind,Except.pure,
        done_,release,StateT.pure]
    have outer := VM.growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ full
    have action : resume tid ⟨k,answers,[],none,cpu⟩ = .ok (0,⟨final,answers,[],none,cpu⟩) := outer
    change answers = [] ∧ true = true ∧ r.kernel = final ∧ r.events = []
    cases answers <;> simp [Syscalls.run,runOutcome,StateT.run,Functor.map,StateT.map,action,bind,Except.bind,pure,Except.pure] at run
    cases run
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- Retrying a pause preserves the reporter and its original caller, now
saved in the task's interrupted phase with ERESTARTNOHAND. -/
theorem pause_resume_row {s u : KernelState} {tid p j t entry answers es}
    (old : Holds rules tid p (.reporter j) s) (mi : MachineInv s)
    (found : s.external.task? tid = some t) (block : t.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Holds rules tid p (.reporter j) u ∧ taskResume? u tid = taskResume? s tid ∧
      (∀ a, taskByte u tid a = taskByte s tid a) ∧ answers = [] ∧ t.signalPending = true ∧
      u.external.current = s.external.current ∧
      ∃ after, u.external.task? tid = some after ∧ after.phase = .interrupted entry .ERESTARTNOHAND := by
  have off := Procs.blocked_off_current mi.procs.choose_spec.tasks found block
  obtain ⟨r,run,target⟩ := ProvableZdr.Gate.Proof.Resume.resume_cases step
  obtain ⟨empty,sig,eq,_⟩ := pause_retry_kernel mi.pid1.noKvm found block off run
  let after := {t with phase := Task.Phase.interrupted entry .ERESTARTNOHAND}
  have kernel : u.external = afterSleepInterrupt s.external tid t entry := (congrArg (fun v : KernelState => v.external) target).trans eq
  have hit : u.external.task? tid = some after := by
    rw [kernel]
    change (KernelData.setTask _ tid _).task? tid = _
    simp [task?_setTask,after]
  let v : Resume := ⟨true,entry.returnPoint.rip.toNat,entry.context⟩
  have prior : taskResume? s tid = some v := by simp [taskResume?,found,block,v]
  have same : taskResume? u tid = taskResume? s tid := by rw [prior]; simp [taskResume?,hit,after,v]
  have bytes (a : Nat) : taskByte u tid a = taskByte s tid a := by
    simp only [taskByte,hit,found,Option.bind_eq_bind,Option.bind_some,after]
    rw [kernel]
    rfl
  have noBlock : BlockedAt u tid p := by
    intro next _ _ h stunned
    cases Option.some.inj (hit.symm.trans h)
    cases stunned
  have rows := resources_of_task (u := u) (fun next h => by cases Option.some.inj (found.symm.trans h); exact ⟨after,hit,rfl,rfl⟩)
    (by rw [kernel] <;> rfl) (by rw [kernel] <;> rfl) (by rw [kernel] <;> rfl) (old.2.1 v prior).1 (SetupChannels.of_row old.2.1 prior)
  exact ⟨reporter_of_park old same bytes noBlock rows,same,bytes,empty,sig,by rw [kernel] <;> rfl,after,hit,rfl⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
