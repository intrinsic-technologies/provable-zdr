import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedWalk
import ProvableZdr.Gate.Proof.Machine.Fields.MasksResume

/-! # `Ranged` along a resume decision

The main proof's `MaskSteps.resume_masks` walk with `Ranged` in place of `Rows`. The resumed wait's
body is the only part that changes signal fields:

* pipe reads, a pipe write's interruption, the vsock connect retry and `nanosleep` are setter
  frames on the main proof (`SetterFrame.PipeIO`, `SetterFrame.VsockCall.resume`,
  `SetterFrame.ClockRead`);
* `pause` and an interrupted `wait4` change nothing;
* the vsock transfer retries, the pipe write retry and the `wait4` retry are premises
  (`ResumeBodies`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open LinuxUser.Syscalls.Socket

theorem Ranged.of_tables {k u : KernelData} (tasks : u.tasks = k.tasks) (procs : u.processes = k.processes)
    (r : Ranged k) : Ranged u :=
  Ranged.of_retained (fun q => by simp only [KernelData.task?, tasks])
    (fun pid p f => by simpa only [KernelData.process?, procs] using f) r

/-- The retried bodies whose signal effect is not a setter frame. -/
structure ResumeBodies : Prop where
  transfer : ∀ (it : SocketTransfer) (send intr : Bool) {c mid : Context} {out : Outcome},
    Files.DeliveryReady c.kernel → OnlyVsockSockets c.kernel →
    (Vsock.resumeTransfer it send intr).run c = .ok (out, mid) → Ranged c.kernel → Ranged mid.kernel
  write : ∀ (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) {c mid : Context} {out : Outcome},
    Files.DeliveryReady c.kernel → OnlyVsockSockets c.kernel →
    (Pipe.resumeWrite file buffers count written).run c = .ok (out, mid) → Ranged c.kernel → Ranged mid.kernel
  wait : ∀ (target : WaitTarget) (address usage : BitVec 64) {c mid : Context} {out : Outcome},
    Files.DeliveryReady c.kernel → OnlyVsockSockets c.kernel →
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage false).run c =
      .ok (out, mid) → Ranged c.kernel → Ranged mid.kernel

theorem body_ranged (bodies : ResumeBodies) {tid t e wait body} {c mid : Context} {out}
    (gate : GateWait wait) (pick : Resume.ChosenBody tid t e wait body)
    (old : Ranged c.kernel) (ready : Files.DeliveryReady c.kernel) (sockets : OnlyVsockSockets c.kernel)
    (ran : body.run c = .ok (out, mid)) : Ranged mid.kernel := by
  cases wait <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w with
    | connect => cases pick <;> rename_i eq <;> cases eq <;>
        exact Ranged.of_setter (SetterFrame.VsockCall.resume _ _ ran) old
    | send => cases pick <;> rename_i eq <;> cases eq <;> exact bodies.transfer _ _ _ ready sockets ran old
    | receive => cases pick <;> rename_i eq <;> cases eq <;> exact bodies.transfer _ _ _ ready sockets ran old
  case pipeRead | pipeReadv =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact Ranged.of_setter (SetterFrame.PipeIO.interrupt_read _ ran) old
    | retry eq => cases eq; exact Ranged.of_setter (SetterFrame.PipeIO.resume_read _ _ _ ran) old
  case pipeWrite | pipeWritev =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact Ranged.of_setter (SetterFrame.PipeIO.interrupt_write _ _ ran) old
    | retry eq => cases eq; exact bodies.write _ _ _ _ ready sockets ran old
  case child =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact old
    | retry eq => cases eq; exact bodies.wait _ _ _ ready sockets ran old
  case pause => cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact old
  case sleep =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact Ranged.of_setter (SetterFrame.ClockRead.sleep_interrupt _ ran) old
    | retry eq => cases eq; exact Ranged.of_setter (SetterFrame.ClockRead.sleep_resume _ ran) old

/-- A set task whose pending signals and exit work are unchanged. -/
theorem Ranged.setTask_same {k : KernelData} {q : Tid} {t : Task} (new : Task) (row : k.task? q = some t)
    (pend : new.pendingSignals = t.pendingSignals) (work : new.exitWork = t.exitWork) (r : Ranged k) :
    Ranged (k.setTask q new) := by
  refine ⟨?_, ?_, fun pid p found => r.shared pid p found, fun pid p st found => r.group pid p st found,
    fun pid p st found => r.leader pid p st found⟩
  · intro x t' found i mem
    rw [task?_setTask] at found
    split at found
    · cases found; rw [pend] at mem; exact r.pending q t row i mem
    · exact r.pending x t' found i mem
  · intro x t' w found wk
    rw [task?_setTask] at found
    split at found
    · cases found; rw [work] at wk; exact r.work q t w row wk
    · exact r.work x t' w found wk

/-- A set task with unchanged pending signals and no exit work. -/
theorem Ranged.setTask_idle {k : KernelData} {q : Tid} {t : Task} (new : Task) (row : k.task? q = some t)
    (pend : new.pendingSignals = t.pendingSignals) (work : new.exitWork = none) (r : Ranged k) :
    Ranged (k.setTask q new) := by
  refine ⟨?_, ?_, fun pid p found => r.shared pid p found, fun pid p st found => r.group pid p st found,
    fun pid p st found => r.leader pid p st found⟩
  · intro x t' found i mem
    rw [task?_setTask] at found
    split at found
    · cases found; rw [pend] at mem; exact r.pending q t row i mem
    · exact r.pending x t' found i mem
  · intro x t' w found wk
    rw [task?_setTask] at found
    split at found
    · cases found; rw [work] at wk; cases wk
    · exact r.work x t' w found wk

theorem traced_ranged (bodies : ResumeBodies) {k u : KernelData} {tid t e wait}
    (old : Ranged k) (ready : Files.DeliveryReady k) (socks : OnlyVsockSockets k)
    (row : k.task? tid = some t) (phase : t.phase = .blocked e wait) (gate : GateWait wait)
    (trace : Resume.RetryTrace k u tid t e wait) : Ranged u := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec release =>
    have start : Ranged (Resume.started k tid t e) := by
      unfold Resume.started
      refine Ranged.setTask_same _ (k := {k with current := some tid}) row rfl ?_ (Ranged.of_tables (k := k) (u := {k with current := some tid}) rfl rfl old)
      simp [Task.exitWork, phase]
    have prepared : Files.DeliveryReady c.kernel := src ▸
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
    have sock : OnlyVsockSockets c.kernel := src ▸ socks
    have acted := body_ranged bodies gate pick (src ▸ start) prepared sock ran
    have ok := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksResume ProvableZdr.Gate.Proof.MaskSteps.release_ok)
      gate pick prepared sock ran
    have recorded : Ranged committed := by
      cases rec with
      | returns tid task value current hit =>
        refine Ranged.setTask_idle _ hit rfl ?_ acted
        unfold Resume.returnedTask
        cases Errno.restartCode? value <;> simp [Task.exitWork]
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
    exact Ranged.of_tables quiet.tasks quiet.processes (Ranged.of_tables (k := committed) (u := final) rfl rfl recorded)

/-- `Ranged` along a resume, given the three non-setter bodies. -/
theorem ranged_resume (bodies : ResumeBodies) {s u : KernelState} {es tid answers} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) (rs : Ranged s.external) :
    Ranged u.external := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  change Ranged r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  refine Installs.retry_fields (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g) (Q := Ranged)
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
    have rg := Ranged.of_tables held.1.tasks held.1.processes rs
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    obtain ⟨t, e, w, found, phase, _, _, trace⟩ := Resume.resumeStep_trace safe held.2 (waits tid) act
    have done_ := traced_ranged bodies rg safe held.2 found phase (waits tid _ _ _ found phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have f := Resume.Quiets.driver _ sweep
      exact Ranged.of_tables f.tasks f.processes done_
    · cases tail; exact done_

end ProvableZdr.Gate.Proof.KfSigkill
