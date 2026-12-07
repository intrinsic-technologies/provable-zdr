import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.Pid1Frame
import ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps
import ProvableZdr.Gate.Proof.Machine.ParentReadFirst
import ProvableZdr.Gate.Proof.Machine.SleepDescriptors
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! # `Pid1Fds`: forward machine field for PID 1's file descriptors

Boot, network, trigger and reapExternal are proved here. The run, reply, resume and schedule cases
are assembled in `Machine/Pid1Cases.lean`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace Fds

/-- The loader opens no description: every slot is empty, PID 1 is in user mode at the entry
point, and so has no pending or blocked call. -/
theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Pid1Fds s := by
  have empty : ∀ n, descriptorFile? s Spec.Gate.pid1 n = none := by
    intro n
    cases held : descriptorFile? s Spec.Gate.pid1 n with
    | none => rfl
    | some file =>
      simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
      obtain ⟨_, _, _, _, entry, _, opened⟩ := held
      rw [boot_no_files loaded entry.openFileId] at opened
      cases opened
  obtain ⟨_, init, phase⟩ := (boot_pid1_process loaded).2
  have free : ∀ n kind, Pid1OptionalDescriptor s n kind :=
    fun n _ => .inl (by rw [empty n]; rfl)
  have noBlocked : Pid1BlockedSessionDescriptor s := by
    intro task entry it found blocked
    cases Option.some.inj (init.symm.trans found)
    rw [phase] at blocked
    rcases blocked with h | h <;> cases h
  refine ⟨⟨free _ _, free _ _, free _ _, free _ _, free _ _, free _ _, free _ _, free _ _,
    fun n _ => empty n⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro entry n ⟨task, found, pending, _⟩
    cases Option.some.inj (init.symm.trans found)
    rw [phase] at pending
    cases pending
  · rintro entry ⟨task, wait, ofd, found, blocked, _⟩
    cases Option.some.inj (init.symm.trans found)
    rw [phase] at blocked
    cases blocked
  · intro n
    refine ⟨?_, noBlocked⟩
    intro call _ _
    obtain ⟨_, found, pending⟩ := pendingSyscall_lookup call
    cases Option.some.inj (init.symm.trans found)
    rw [phase] at pending
    cases pending
  · intro _ rip _
    rw [(boot_machine (img := Img.image) rfl loaded).entry] at rip
    exact absurd rip (by decide)

theorem step_reply_of_calls {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (source : Extra.ChildSource s) (calls : Pid1CallFds u) (step : Engine.step P s (.reply answers) = .next u es) :
    Pid1Fds u := by
  by_cases reading : ∃ (call : KernelData.PendingSyscall s.external Spec.Gate.pid1) (r : Syscalls.Result),
      s.external.pendingSyscall? Spec.Gate.pid1 = some call ∧ Engine.syscallNumber call.entry.context = 0 ∧
      Syscalls.execute s.external 0 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
      r.outcome = .blocked
  · obtain ⟨call, r, lookup, zero, ran, blocked⟩ := reading
    obtain ⟨current, row, _⟩ := pendingSyscall_lookup call
    simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
      lookup, Engine.replySyscall, Engine.seccompVerdict, mi.seccomp Spec.Gate.pid1 call.task row, zero, ran] at step
    exact fds_parent_blocked_read mi call zero (zero ▸ ran) blocked step
  · exact .of_halves (Pid1Cases.slots_step_reply inv mi sites source step) calls

/-- Every descriptor-field clause survives a PID 1 retry of a VSOCK receive. -/
theorem pid1_receive {h s w u es answers task entry it} (inv : Invariant installed h s w)
    (mi : MachineInv s) (found : s.external.task? Spec.Gate.pid1 = some task)
    (phase : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (step : Engine.step P s (.resume Spec.Gate.pid1 answers) = .next u es) : Pid1Fds u :=
  .of_halves (mi.fds.1.of_back (Pid1Cases.slots_step_resume inv mi step))
    (pid1_receive_resume_facts mi found phase step).1

theorem pid1_sleep {h s w u es answers task entry wait} (inv : Invariant installed h s w)
    (mi : MachineInv s) (found : s.external.task? Spec.Gate.pid1 = some task)
    (blocked : task.phase = .blocked entry wait) (kind : SleepOrPause wait)
    (step : Engine.step P s (.resume Spec.Gate.pid1 answers) = .next u es) : Pid1Fds u :=
  .of_halves (mi.fds.1.of_back (Pid1Cases.slots_step_resume inv mi step))
    (pid1_sleep_or_pause mi found blocked kind step).1

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Pid1Fds u := by
  by_cases parent : tid = Spec.Gate.pid1
  · subst tid
    obtain ⟨_, ran, _⟩ := Resume.resume_cases step
    obtain ⟨task, entry, wait, found, phase, _, _⟩ := Resume.resume_rows
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets
      (ChildCases.reachedWaits inv mi Spec.Gate.pid1) ran
    match wait, phase with
    | .pause, blocked => exact pid1_sleep inv mi found blocked (.inl rfl) step
    | .sleep timer, blocked => exact pid1_sleep inv mi found blocked (.inr ⟨timer, rfl⟩) step
    | .socket (.vsock (.receive it)), blocked => exact pid1_receive inv mi found blocked step
    | _, _ => exact Pid1Cases.fds_step_resume inv mi step
  · exact Pid1Cases.fds_step_resume inv mi step

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Pid1Fds u :=
  Pid1Cases.fds_step_schedule inv mi sites step

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Pid1Fds u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Pid1Fds u :=
  mi.fds.of_view (Pid1View.network step)

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Pid1Fds u := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end Fds
end Fields

end ProvableZdr.Gate.Proof
