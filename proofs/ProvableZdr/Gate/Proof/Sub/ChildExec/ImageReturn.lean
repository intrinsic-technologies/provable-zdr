import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageRun

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

/-- Signal delivery preserves the value installed by a returning handler in
every surviving caller. The trace records that same value on the reply edge. -/
theorem surviving_return {s u tid answers es result value r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (out : result.outcome = .returns value) (done_ : Engine.completeSyscall P s tid result = .next u es)
    (shown : taskResume? u tid = some r) :
    r.pending = false ∧ r.ctx.get .rax = value ∧
      (Edge.mk s (.reply answers) u es).call = some ⟨tid,(Engine.syscallNumber call.entry.context).toNat,
        Engine.syscallArguments call.entry.context,some value.toInt⟩ := by
  obtain ⟨c,delivery⟩ := returning_delivery out done_
  obtain ⟨_,found,_⟩ := pendingSyscall_lookup c
  let m := Engine.resumeSyscall {s with external := result.kernel} c (Engine.returnFromSyscall c.entry value)
  have start : m.external.task? tid = some {c.task with phase := .user} := by simp [m,Engine.resumeSyscall,task?_setTask]
  obtain ⟨⟨_,ready,_⟩,_⟩ := KernelFrame.handlerKept mi pending ran
  have good : Files.DeliveryReady m.external :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Schedule ProvableZdr.Gate.Proof.Extra.KernelStop.ready_set) ready found rfl
  have bare : ∀ t, m.external.task? tid = some t → t.rseq = none := by
    intro t ht
    cases Option.some.inj (start.symm.trans ht)
    exact KernelFrame.handler_unregistered mi call ran tid c.task found
  obtain ⟨phases,_⟩ := PhaseFrame.delivery good bare delivery
  obtain ⟨t,atTask,alive⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialTrace
    ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig.live_of_resume) shown
  have noExit : t.exitWork = none := by cases ph : t.phase <;> simp [Task.exitWork,ph]; exact (alive _ ph).elim
  obtain ⟨old,h,phase⟩ := phases _ _ atTask noExit
  cases Option.some.inj (start.symm.trans h)
  have user : t.phase = .user := phase
  have machine : u = {m with external := u.external} := by
    rcases delivery_cpu good delivery with eq | ⟨_,_,impossible,_⟩
    · exact eq
    · cases impossible
  have ax : (Machine.ThreadContext.capture u).get .rax = value := by
    calc
      _ = (Machine.ThreadContext.capture m).get .rax := by
        have projected := congrArg (fun z : KernelState => (Machine.ThreadContext.capture z).get .rax) machine
        exact projected
      _ = value := Contracts.Attempt.complete_rax _ _
  simp only [taskResume?,atTask,Option.bind_eq_bind,Option.bind_some,user] at shown
  split at shown <;> cases shown
  exact ⟨rfl,ax,by simp [Edge.call,call.selected,pending,atTask,user,ax]⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
