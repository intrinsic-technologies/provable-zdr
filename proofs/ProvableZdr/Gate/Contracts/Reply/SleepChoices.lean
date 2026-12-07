import ProvableZdr.Gate.Contracts.Cleanup.TimerPacket
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.VM.Reply

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

set_option quotPrecheck false in
local notation "timerInput" => (privconst% ProvableZdr.Gate.Contracts.Cleanup.TimerPacket ProvableZdr.Gate.Proof.Cleanup.timerInput)
set_option quotPrecheck false in
local notation "runningTimer" => (privconst% ProvableZdr.Gate.Contracts.Cleanup.TimerPacket ProvableZdr.Gate.Proof.Cleanup.running)
set_option quotPrecheck false in
local notation "wakeKernel" => (privconst% ProvableZdr.Gate.Contracts.Cleanup.Wake ProvableZdr.Gate.Proof.Cleanup.wakeKernel)

/-- With two valid clock words a due PID 1 sleep either parks the parent or
is rejected by the scheduler. The unchanged address spaces and backing pass
the rseq guard independently of any registrations in other processes. -/
private theorem due_sleep_choices {s : KernelState} {task entry timer sec ns time} (kvm : VM.NoKvm s.external)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep timer))
    (off : s.external.current ≠ some pid1) (fits : sec < 2^64)
    (sample : s.external.time.observe timer.deadline.clock ⟨BitVec.ofNat 64 sec,ns⟩ = some time)
    (due : timer.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds) :
    let d := Decision.resume pid1 [.value sec,.value ns]
    Engine.step P s d = .reject ∨ ∃ u, Engine.step P s d = .next u [] := by
  have ran := (privconst% ProvableZdr.Gate.Contracts.Cleanup.Wake ProvableZdr.Gate.Proof.Cleanup.timer_run_packet)
    [] (Engine.cpuInfo P) kvm found blocked off fits sample due
  simp only [List.isEmpty_nil,ite_true] at ran
  have kept : Rseq.areasKept s.external (wakeKernel s.external task entry time) = true :=
    VM.areasKept_of_memory rfl rfl
  let choices (r : Step.Result) := r = .reject ∨ ∃ u, r = .next u []
  change choices (Engine.step P s (.resume pid1 [.value sec,.value ns]))
  simp only [Engine.step,ran,Rseq.guardTransition,kept,ite_true]
  repeat' first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩ | split

/-- Exhaustive result of a resume on a quiet blocked release timer. Missing,
invalid, interrupt and surplus answers cannot cause a gap or a broken invariant. -/
theorem release_sleep_choices {h s w answers task entry timer}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep timer)) (off : s.external.current ≠ some pid1) :
    Engine.step P s (.resume pid1 answers) = .reject ∨
      ∃ u, Engine.step P s (.resume pid1 answers) = .next u [] := by
  have quiet := inv.endpoint.pid1Quiet.not_pending found
  by_cases interrupt : answers.head? = some .interrupt
  · obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp interrupt
    exact .inl (Cleanup.pid1_nanosleep_reject_interrupt rest found blocked off quiet)
  have invalid {err : ReplyError} (kind : err = .missing ∨ err = .invalid)
      (bad : ∀ ctx : Syscalls.Context, ctx.kernel = s.external → ctx.answers = answers →
        Time.Nanosleep.resume timer (runningTimer ctx task entry) = .error (.input err)) :
      Engine.step P s (.resume pid1 answers) = .reject :=
    (privconst% ProvableZdr.Gate.Contracts.Cleanup.TimerPacket ProvableZdr.Gate.Proof.Cleanup.invalid_engine)
      found blocked off interrupt kind bad
  cases parsed : timerInput s.external.time timer answers with
  | missing =>
    apply Or.inl
    apply invalid (Or.inl (rfl : ReplyError.missing = .missing))
    intro ctx kernel packet
    rw [(privconst% ProvableZdr.Gate.Contracts.Cleanup.TimerPacket ProvableZdr.Gate.Proof.Cleanup.read_timer)]
    have key : timerInput (runningTimer ctx task entry).kernel.time timer (runningTimer ctx task entry).answers =
        timerInput s.external.time timer answers := by
      change timerInput ctx.kernel.time timer ctx.answers = _
      rw [kernel,packet]
    rw [key,parsed]
  | invalid =>
    apply Or.inl
    apply invalid (Or.inr (rfl : ReplyError.invalid = .invalid))
    intro ctx kernel packet
    rw [(privconst% ProvableZdr.Gate.Contracts.Cleanup.TimerPacket ProvableZdr.Gate.Proof.Cleanup.read_timer)]
    have key : timerInput (runningTimer ctx task entry).kernel.time timer (runningTimer ctx task entry).answers =
        timerInput s.external.time timer answers := by
      change timerInput ctx.kernel.time timer ctx.answers = _
      rw [kernel,packet]
    rw [key,parsed]
  | fired sec ns time rest =>
    obtain ⟨rfl,fits,sample,due⟩ :=
      (privconst% ProvableZdr.Gate.Contracts.Cleanup.TimerPacket ProvableZdr.Gate.Proof.Cleanup.fired_packet)
        (k := s.external) parsed
    cases rest with
    | nil => exact due_sleep_choices inv.endpoint.noKvm found blocked off fits sample due
    | cons extra rest => exact .inl (Cleanup.pid1_sleep_expiry_reject_extra extra rest inv.endpoint.noKvm found blocked off fits sample due)

end ProvableZdr.Gate.Contracts.Reply
