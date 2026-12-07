import ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents
import ProvableZdr.Gate.Contracts.Reply.ResumeEvents
import ProvableZdr.Gate.Contracts.Reply.WaitEvents
import ProvableZdr.Gate.Proof.Machine.ChildResume

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUser.Syscalls

private def ReadyWait (t : Task) (k : KernelData) : Prop :=
  k.task? pid1 = some t ∧ k.current ≠ some pid1 ∧ k.hostFacts.nestedPidNamespace = .known false

private theorem readyGrow (k : KernelData) (t : Task) (id start count perms kind) (was : ReadyWait t k) :
    ReadyWait t (StackGrowth.grow k id start count perms kind) := by
  unfold StackGrowth.grow
  split <;> exact was

private theorem regular {k : KernelData} {task entry wait answers cpu r op}
    (ready : ReadyWait task k) (phase : task.phase = .blocked entry wait)
    (quiet : task.signalPending = false) (group : task.process = .namespaceInit)
    (gate : GateWait wait)
    (which : (waitOperations pid1 task entry wait).resume = .asCurrent op)
    (body : ∀ {ctx last : Context} {out}, ctx.kernel.hostFacts.nestedPidNamespace = .known false →
      ctx.kernel.currentTask?.map Task.process = some .namespaceInit →
      op.run ctx = .ok (out,last) → last.events = ctx.events)
    (ran : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) : NoStreams r.events := by
  apply ResumeEvents.run (site := ReadyWait task) ready (fun k => readyGrow k task) _ ran
  intro ctx v last start took old
  apply ResumeEvents.asCurrent start.1 phase start.2.1 quiet which _ took old
  intro c out next kernel actual prior
  refine (body ?_ ?_ actual) ▸ prior
  · rw [kernel]
    exact start.2.2
  · rw [kernel]
    change ((({ctx.kernel with current := some pid1}.setTask pid1 {task with phase := .syscall entry}).task?
      pid1).map Task.process) = some .namespaceInit
    rw [task?_setTask,ite_eq_left rfl]
    exact congrArg some group

/-- Each reached wait other than a pause, sleep or AF_VSOCK send is silent on the stream channel. -/
theorem nonsend_resume_events {h s w task entry wait answers r}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1)
    (gate : GateWait wait) (awake : ∀ timer, wait ≠ .sleep timer) (active : wait ≠ .pause)
    (notSend : ∀ it, wait ≠ .socket (.vsock (.send it)))
    (ran : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r) : NoStreams r.events := by
  obtain ⟨parent,source,group,_⟩ := inv.endpoint.pid1Process.task
  have same : parent = task := Option.some.inj (source.symm.trans found)
  subst parent
  have ready : ReadyWait task s.external := ⟨found,off,inv.endpoint.pid1Process.rootNamespace⟩
  cases wait <;> first
    | exact False.elim gate
    | exact False.elim (awake _ rfl)
    | exact False.elim (active rfl)
    | exact regular ready phase (inv.endpoint.pid1Quiet.not_pending found) group gate rfl
        (fun _ _ took => TransferEvents.pipeReadResume _ _ _ took) ran
    | exact regular ready phase (inv.endpoint.pid1Quiet.not_pending found) group gate rfl
        (fun a b c => PipeWriteEvents.resume _ _ _ _ a b c) ran
    | exact regular ready phase (inv.endpoint.pid1Quiet.not_pending found) group gate rfl
        (fun _ _ took => wait_resume_events _ _ _ took) ran
    | skip
  rename_i socket
  cases socket <;> try exact False.elim gate
  rename_i vw
  cases vw <;> first
    | exact False.elim (notSend _ rfl)
    | exact regular ready phase (inv.endpoint.pid1Quiet.not_pending found) group gate rfl
        (fun _ _ took => TransferEvents.vsockReadResume _ _ took) ran
    | exact regular ready phase (inv.endpoint.pid1Quiet.not_pending found) group gate rfl
        (fun _ _ took => TransferEvents.vsockConnectResume _ _ took) ran

end ProvableZdr.Gate.Contracts.Reply
