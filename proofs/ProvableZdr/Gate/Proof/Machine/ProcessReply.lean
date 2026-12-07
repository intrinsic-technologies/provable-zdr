import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Proof.MachineProcsReturn
import ProvableZdr.Gate.Proof.MachineProcsSwitch
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A returning handler restores its caller before delivering signals. The process
facts therefore hold through the return even when the caller needs signal delivery or rseq. -/
theorem complete_returning_of_rows {s u : KernelState} {tid r es child value}
    (rows : ∀ call : KernelData.PendingSyscall r.kernel tid,
      Facts (r.kernel.setTask tid {call.task with phase := .user}) child) (empty : r.kernel.pendingExecs.isEmpty = true)
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .returns value)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at done_
  split at done_ <;> try contradiction
  split at done_
  · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp [caller] at done_
  | some call =>
    simp only [caller] at done_
    let ret := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
    have facts : Facts ret.external child := rows call
    have live : Files.DeliveryReady ret.external := by
      refine ⟨ready.root, ?_, ready.actions⟩
      change ((r.kernel.setTask tid {call.task with phase := .user}).task? pid1).map Task.process = _
      rw [task?_setTask]
      split
      · subst tid
        have origin := ready.init
        rw [show r.kernel.task? pid1 = some call.task from Option.get_mem call.present] at origin
        exact origin
      · exact ready.init
    exact facts.delivery empty live done_

theorem complete_returning {s u : KernelState} {tid r es child value}
    (old : Facts r.kernel child) (empty : r.kernel.pendingExecs.isEmpty = true)
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .returns value)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child :=
  complete_returning_of_rows (fun call => (returned_facts call old.domain old.tasks old.groups
    old.parents old.leaders old.noNotification old.initParent old.waits).toFacts) empty ready out done_

/-- A scalar copy-out can modify backing and mappings, including on the scalar fault path. -/
theorem Facts.writeScalar {ctx mid : Context} {n addr value b child} (old : Facts ctx.kernel child)
    (run : ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value).run ctx = .ok (b, mid)) : Facts mid.kernel child :=
  (MemoryFrame.scalar run).holds old

theorem Facts.cloneStart {k : KernelData} {address answers cpu r child} (old : Facts k child)
    (ran : Syscalls.run k answers (Clone.start address) cpu = .ok r) : Facts r.kernel child := by
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  rw [kernel]
  unfold Clone.start at body
  apply Installs.retry_fields (P := fun g => Facts g child) (Q := fun g => Facts g child)
    (fun _ id start count perm kind prev => prev.grow id start count perm kind) _ old body
  intro c mid value prior accepted
  obtain ⟨_, next, got, tail⟩ := run_bind_ok accepted
  obtain ⟨rfl, _⟩ := run_getCurrent got
  split at tail
  · obtain ⟨_, _, store, finish⟩ := run_bind_ok tail
    cases finish
    exact prior.writeScalar (n := 4) store
  · cases tail
    exact prior

theorem start_completed {s u : KernelState} {tid task ctx address answers r es child}
    (mi : MachineInv s) (old : Facts s.external child) (found : s.external.task? tid = some task)
    (phase : task.phase = .starting ctx address)
    (ran : Syscalls.run s.external answers (Clone.start address) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    Facts u.external child := by
  have first := old.cloneStart ran
  have handled := Walk.run_action (Walk.cloneStart address) ran
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have live := (handled.started tid).2 ready
  have atTask : r.kernel.task? tid = some task := by
    simpa only [KernelData.task?, (StartFields.tables ran).1] using found
  apply Facts.delivery (s := {ctx.installUser s with
    external := r.kernel.modifyTask tid fun t => {t with phase := .user}}) _
    (handled.replied.files.execs mi.childCalls.gate.noExec) live done_
  apply first.modifyTask_view
  · intro t got
    cases Option.some.inj (got.symm.trans atTask)
    simp only [rowView, phase, phaseKind]
  · exact fun _ _ => .inl rfl

end ProvableZdr.Gate.Proof.Procs
