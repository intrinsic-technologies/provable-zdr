import ProvableZdr.Gate.Proof.Machine.Fields.MasksTransfer
import ProvableZdr.Gate.Proof.Machine.Fields.MasksWait

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

private theorem body_rows {tid t e wait body} {c mid : Context} {out}
    (gate : GateWait wait) (pick : Resume.ChosenBody tid t e wait body)
    (old : Rows c.kernel) (ready : Files.DeliveryReady c.kernel) (ran : body.run c = .ok (out,mid)) :
    Rows mid.kernel := by
  cases wait <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w with
    | connect => cases pick <;> rename_i eq <;> cases eq <;> exact (Safe.connect _ _ ⟨old,ready⟩ ran).1
    | send => cases pick <;> rename_i eq <;> cases eq <;> exact (Safe.resumeSend _ _ ⟨old,ready⟩ ran).1
    | receive => cases pick <;> rename_i eq <;> cases eq <;> exact (Safe.resumeReceive _ _ ⟨old,ready⟩ ran).1
  case pipeRead | pipeReadv =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact old.setter (SetterFrame.PipeIO.interrupt_read _ ran)
    | retry eq => cases eq; exact old.setter (SetterFrame.PipeIO.resume_read _ _ _ ran)
  case pipeWrite | pipeWritev =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact old.setter (SetterFrame.PipeIO.interrupt_write _ _ ran)
    | retry eq => cases eq; exact (Safe.resumeWrite _ _ _ _ ⟨old,ready⟩ ran).1
  case child =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact old
    | retry eq => cases eq; exact Masked.wait _ _ _ false old ran
  case pause => cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact old
  case sleep =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact old.setter (SetterFrame.ClockRead.sleep_interrupt _ ran)
    | retry eq => cases eq; exact old.setter (SetterFrame.ClockRead.sleep_resume _ ran)

private theorem release_ok {tid t e wait body} {c mid : Context} {out}
    (gate : GateWait wait) (pick : Resume.ChosenBody tid t e wait body)
    (ready : Files.DeliveryReady c.kernel) (sockets : OnlyVsockSockets c.kernel)
    (ran : body.run c = .ok (out,mid)) : Resume.ReleaseOk wait.references mid.kernel := by
  have ops := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.operationsReady)
    ready tid t e gate
  suffices picked : Ends c.kernel body ∧ Resume.LicensedFrom
      (fun g => Files.DeliveryReady g ∧ OnlyVsockSockets g) wait body from
    picked.2 ⟨ready,sockets⟩ (picked.1 (.refl _) ran).1 ran
  cases pick with
  | interrupt eq => exact ops.1 _ eq
  | retry eq | signal eq =>
    rcases ops.2 with ⟨b,shape,walk,license⟩ | ⟨b,shape,walk,license⟩ <;>
      cases eq.symm.trans shape <;> exact ⟨walk,license⟩

private theorem traced {k u : KernelData} {tid t e wait}
    (old : Rows k) (ready : Files.DeliveryReady k) (socks : OnlyVsockSockets k)
    (row : k.task? tid = some t) (phase : t.phase = .blocked e wait) (gate : GateWait wait)
    (trace : Resume.RetryTrace k u tid t e wait) : Rows u := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec release =>
    have start : Rows (Resume.started k tid t e) := by
      apply (old.tables (u := {k with current := some tid}) rfl rfl).set row
      exact ⟨id, (fun _ => by simp [Task.exitWork, phase]), fun _ _ mem _ => mem⟩
    have prepared : Files.DeliveryReady c.kernel := src ▸
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
    have sock : OnlyVsockSockets c.kernel := src ▸ socks
    have acted := body_rows gate pick (src ▸ start) prepared ran
    have ok := release_ok gate pick prepared sock ran
    have recorded : Rows committed := by
      cases rec with
      | returns owner task value current hit =>
        have live := LinuxLemmas.ResumeCurrent.returns_live gate pick.chosen (fun t' sel => by
          rw [src] at sel
          have now : (Resume.started k tid t e).currentTask? = some {t with phase := .syscall e} := by
            unfold KernelData.currentTask?
            simp [Resume.started, task?_setTask]
          cases now.symm.trans sel
          rfl) ran
        have alive : task.exitWork = none := live task (by
          unfold KernelData.currentTask?
          change mid.kernel.current.bind mid.kernel.task? = _
          rw [current]
          exact hit)
        apply acted.set hit
        exact ⟨id, (fun _ => alive), fun _ _ mem _ => mem⟩
      | blocked | exits => exact acted
    let final := {committed with current := Resume.restoredSelection k committed out}
    have moved : Resume.ReleaseOk wait.references final :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.ReleaseOk.moved) ok
        (by cases rec <;> rfl) (by cases rec <;> rfl)
    have license : Resume.ReleaseOk (wait.releaseOrder final.openFileHeld) final := by
      rcases moved with vsock | plain
      · exact .inl vsock
      · exact .inr (fun f mem => plain f
          ((privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.releaseOrder_sub) gate _ mem))
    have quiet := Resume.releaseMany license release
    exact (recorded.tables (u := final) rfl rfl).tables quiet.tasks quiet.processes

/-- Every accepted retry preserves the mask and the SIGKILL queue condition, including
a blocked retry, a short copy and a resume that stages group exit. -/
theorem resume_masks {s u : KernelState} {es tid answers} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have masks := Rows.of_fields mi.masks
  apply Rows.fields
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  change Rows r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  refine Installs.retry_fields (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g) (Q := Rows)
    (fun g id start count perm kind held => ?_) (fun held run => ?_) ⟨.refl _, mi.sockets⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · unfold withDriverReleaseOnCompletion at run
    have tail := Transfers.run_get_bind run
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value, mid, act, tail⟩ := run_bind_ok tail
    have m := masks.tables held.1.tasks held.1.processes
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace safe held.2 (waits tid) act
    have done_ := traced m safe held.2 found phase (waits tid _ _ _ found phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have f := Resume.Quiets.driver _ sweep
      exact done_.tables f.tasks f.processes
    · cases tail; exact done_

end ProvableZdr.Gate.Proof.MaskSteps
