import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialReturn
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialWait
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

theorem startAt (q : Tid) {s u : KernelState} {tid addr answers es r} {ctx : Machine.ThreadContext}
    (mi : MachineInv s)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    KeptAt q s.external u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have held := Walk.run_action (Walk.cloneStart addr) ran
  exact Eq.trans (deliveryAt q ((held.started tid).2 ready) done_)
    (Eq.trans (modifiedAt q _ tid _ (fun _ => rfl)) (of_tasks_at q (StartFields.tables ran).1))

theorem start {s u : KernelState} {tid addr answers es r} {ctx : Machine.ThreadContext}
    (mi : MachineInv s)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    Kept s.external u.external :=
  startAt pid1 mi ran done_

theorem exit {s u : KernelState} {answers es tid t work r}
    (mi : MachineInv s) (current : s.external.current = some tid) (found : s.external.task? tid = some t)
    (phase : t.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Kept s.external u.external := by
  obtain ⟨child,facts⟩ := mi.procs
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨out,mid,next,⟨v,growth,stores⟩,_,eq⟩ := CleanupStores.cleanup_result facts.waits current found stage ran
    rw [completed_exit out done_,eq]
    have later : Kept v mid := by cases Procs.MemoryFrame.of_stores stores; rfl
    exact Eq.trans (modified _ tid _ (fun _ => rfl)) (Eq.trans later (of_tasks growth.quiet.tasks))
  | release =>
    obtain ⟨out,v,base,events,growth,rfl,_,fields,_⟩ := exit_release_result mi.pid1.noKvm mi.sockets current found stage ran
    rw [completed_exit out done_]
    exact Eq.trans (of_tasks fields.tasks) (Eq.trans (modified _ tid _ (fun _ => rfl)) (of_tasks growth.quiet.tasks))
  | notify =>
    have off : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨p,hit,_,alive,_⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (found.symm.trans hit)
      simp [Task.exitWork,phase] at alive
    obtain ⟨out,v,status,reported,growth,retired,shape⟩ := exit_notify_result mi current found phase stage ran
    let marked := (VM.retireExitTask v tid t.process).modifyProcess tid.toProcessId fun p =>
      {p with groupExit := some status, leaderExitStatus := some reported}
    have same : Kept v marked := congrArg (Option.map Task.credentials) ((retired.task pid1).trans (ite_eq_right off))
    rw [completed_exit out done_]
    rcases shape with eq | eq <;> rw [eq]
    · exact Eq.trans same (of_tasks growth.quiet.tasks)
    · exact Eq.trans (reap marked _) (Eq.trans same (of_tasks growth.quiet.tasks))

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
