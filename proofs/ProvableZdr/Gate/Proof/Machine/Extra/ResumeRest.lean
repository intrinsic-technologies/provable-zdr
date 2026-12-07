import ProvableZdr.Gate.Proof.Machine.Extra.RetryWrite

/-! The last branch of the resume of `InvariantExtra.stop_step`: the retried pipe and VSOCK
transfers of PID 1 and the gate copy's status write. `ResumeRest.of_guards` classifies the wait
from the negated guards and the stop field; each wait is one lemma. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The blocked waits left to the last branch of the resume of `stop_step`. -/
inductive ResumeRest (s : KernelState) (tid : Tid) (entry : SyscallEntry) : Wait → Prop
  /-- PID 1's scalar pipe read. -/
  | pipeRead (f b n) : tid = pid1 → ResumeRest s tid entry (.pipeRead f b n)
  /-- PID 1's scalar pipe write. -/
  | pipeWrite (f b n d) : tid = pid1 → ResumeRest s tid entry (.pipeWrite f b n d)
  /-- PID 1's VSOCK send. -/
  | send (it) : tid = pid1 → ResumeRest s tid entry (.socket (.vsock (.send it)))
  /-- PID 1's VSOCK receive. -/
  | receive (it) : tid = pid1 → ResumeRest s tid entry (.socket (.vsock (.receive it)))
  /-- The gate copy's status write. -/
  | childWrite (f b n d) : tid ≠ pid1 → childExecutable s tid ≠ some 4 →
      Engine.syscallNumber entry.context = 1 → ResumeRest s tid entry (.pipeWrite f b n d)

/-- The waits left after pause, PID-1 sleep, wait4 and connect, outside the engine copy. -/
theorem ResumeRest.of_guards {h s tid task entry wait} (stop : KernelStop h s) (mi : MachineInv s)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (otherWait : wait ≠ .pause) (otherTimer : ∀ timer, tid = pid1 → wait ≠ .sleep timer)
    (wait4 : ¬∃ wanted addr usage, tid = pid1 ∧ wait = .child wanted addr usage)
    (connect : ¬(tid = pid1 ∧ ∃ file, wait = .socket (.vsock (.connect file))))
    (engine : ¬(tid ≠ pid1 ∧ childExecutable s tid = some 4)) :
    ResumeRest s tid entry wait := by
  by_cases init : tid = pid1
  · subst init
    have pa := (stop.blocked _ _ _ _ found blocked (.inl rfl)).2.2.2 rfl
    cases wait with
    | child target addr usage => exact (wait4 ⟨target,addr,usage,rfl,rfl⟩).elim
    | pipeRead f b n => exact .pipeRead f b n rfl
    | pipeReadv f bs n => exact pa.elim
    | pipeWrite f b n d => exact .pipeWrite f b n d rfl
    | pipeWritev f bs n d => exact (measured_not_writev (mi.pid1Ctx.blocked found blocked) pa).elim
    | pause => exact (otherWait rfl).elim
    | sleep timer => exact (otherTimer timer rfl rfl).elim
    | socket sw =>
      cases sw with
      | vsock v =>
        cases v with
        | send it => exact .send it rfl
        | receive it => exact .receive it rfl
        | connect f => exact (connect ⟨rfl,f,rfl⟩).elim
    | _ => simp [ParentWaitArgs] at pa
  · have scope : tid = pid1 ∨ childExecutable s tid ≠ some 4 := .inr (fun copy => engine ⟨init,copy⟩)
    rcases (stop.blocked _ _ _ _ found blocked scope).2.2.1 init with ⟨_,rfl⟩ | ⟨number,f,b,n,d,rfl⟩
    · exact (otherWait rfl).elim
    · exact .childWrite f b n d init (fun copy => engine ⟨init,copy⟩) number

/-- PID 1's retried scalar pipe read: it returns the queued bytes or end of file, is
interrupted, or blocks again on the same wait. -/
theorem pid1_pipe_read_retry_step {h s u w t entry f b n answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.pipeRead f b n))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u :=
  transfer_retry_of inv mi stop found blocked (.inl ⟨f,b,n,rfl⟩) (fun child => (child rfl).elim)
    (reblocked_pipe_read stop found blocked) step

/-- PID 1's retried scalar pipe write: it completes, is interrupted, or blocks again on the
suffix of its buffer with the bytes already written added to its count. -/
theorem pid1_pipe_write_retry_step {h s u w t entry f b n d answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.pipeWrite f b n d))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u :=
  transfer_retry_of inv mi stop found blocked (.inr (.inr (.inl ⟨f,b,n,d,rfl⟩)))
    (fun child => (child rfl).elim) (reblocked_pipe_write stop found blocked) step

/-- PID 1's retried VSOCK send that makes progress: it completes, fails with the socket's error,
or blocks again on the advanced iterator. -/
theorem pid1_send_retry_step {h s u w t entry it answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.send it))))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u :=
  transfer_retry_of inv mi stop found blocked (.inr (.inr (.inr (.inr (.inl ⟨it,rfl⟩)))))
    (fun child => (child rfl).elim) (reblocked_send stop found blocked) step

/-- PID 1's retried VSOCK receive that makes progress: it returns the received bytes, end of
stream or the socket's error. -/
theorem pid1_receive_retry_step {h s u w t entry it answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.receive it))))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u :=
  transfer_retry_of inv mi stop found blocked (.inr (.inr (.inr (.inr (.inr ⟨it,rfl⟩)))))
    (fun child => (child rfl).elim) (reblocked_receive stop found blocked) step

/-- The gate copy's retried status write: it completes, blocks again on the suffix of its
buffer, or takes the fatal SIGPIPE and leaves the copy exiting. -/
theorem child_write_retry_step {h s u w tid t entry f b n d answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s)
    (found : s.external.task? tid = some t) (blocked : t.phase = .blocked entry (.pipeWrite f b n d))
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume tid answers,u,es⟩]) u :=
  transfer_retry_of inv mi stop found blocked (.inr (.inr (.inl ⟨f,b,n,d,rfl⟩)))
    (fun _ => .inr (.inr (.inl ⟨f,b,n,d,rfl⟩))) (reblocked_pipe_write stop found blocked) step

/-- The last branch of the resume of `stop_step`. -/
theorem transfer_retry_step {h s u w tid task entry wait answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (rest : ResumeRest s tid entry wait)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  cases rest with
  | pipeRead f b n init =>
    subst init; exact pid1_pipe_read_retry_step inv mi stop found blocked step
  | pipeWrite f b n d init =>
    subst init; exact pid1_pipe_write_retry_step inv mi stop found blocked step
  | send it init =>
    subst init; exact pid1_send_retry_step inv mi stop found blocked step
  | receive it init =>
    subst init; exact pid1_receive_retry_step inv mi stop found blocked step
  | childWrite f b n d _ _ _ =>
    exact child_write_retry_step inv mi stop found blocked step

end ProvableZdr.Gate.Proof.Extra.KernelStop
