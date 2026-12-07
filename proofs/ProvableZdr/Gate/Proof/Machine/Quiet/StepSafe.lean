import ProvableZdr.Gate.Proof.MachineProcsSleep
import ProvableZdr.Gate.Proof.SiteCase
import LinuxUserProofs.Step.Execution
import LinuxUserProofs.Musl.Write
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan
import X86Proofs.Refine.Regions

/-! # Steps that never break an invariant and stop only for the environment

`StepSafe` is needed for decisions that are neither network events nor engine turns
(`SiteCase.quiet_of_nonemitting`, `SiteCase.siteCase`). It splits by decision:

- `reapExternal` is proved (`reap_safe`): an external reap is accepted or rejected.
- `trigger` is proved from `MachineInv.timers` (`trigger_safe`): with no armed timer it is
  rejected (`VM.engine_trigger_unarmed`).
- `network` is outside the hypothesis.
- The instruction attempts are the named program part `RunSafe`. An attempt's gaps come from the
  instruction it decodes and from what the generated step does with it, so they are facts about
  PID 1's and the pre-`execve` child's code.
- The kernel parts `ScheduleSafe`, `ReplySafe` and `ResumeSafe` are named. Their gaps come from the
  syscall handlers (`Step.Result.ofStop`), from signal delivery (`Engine.writeFrame`'s XSAVE and CET
  frames, a stop signal's default action) and from the engine's own checks
  (`Engine.completeSyscall`, `Engine.schedule`'s pending debug trap). -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- What `StepSafe` accepts of a step's result. -/
def SafeResult : Step.Result → Prop
  | .brokenInvariant _ => False
  | .gap g => g.isEnvironment = true
  | _ => True

/-- Program part: an instruction attempt that is no engine turn. -/
def RunSafe : Prop :=
  ∀ {h s w} (i : StepInputs), Invariant installed h s w → engineTurn s (.run i) = false →
    SafeResult (Engine.step P s (.run i))

/-- Kernel part: a schedule that is no engine turn. -/
def ScheduleSafe : Prop :=
  ∀ {h s w} (t : Tid), Invariant installed h s w → engineTurn s (.schedule t) = false →
    SafeResult (Engine.step P s (.schedule t))

/-- Kernel part: a reply that is no engine turn (a syscall's reply, an exit stage, an exec's
completion, a clone child's start, a pending `SIGCHLD` notification). -/
def ReplySafe : Prop :=
  ∀ {h s w} (answers : List Syscalls.Answer), Invariant installed h s w →
    engineTurn s (.reply answers) = false → SafeResult (Engine.step P s (.reply answers))

/-- Kernel part: a resume that is no engine turn. -/
def ResumeSafe : Prop :=
  ∀ {h s w} (t : Tid) (answers : List Syscalls.Answer), Invariant installed h s w →
    engineTurn s (.resume t answers) = false → SafeResult (Engine.step P s (.resume t answers))

/-- Without a registration in the source, the rseq guard has no continuously
registered area to check, independently of what the handler wrote. -/
theorem areasKept_of_source {s : KernelState} (unregistered : NoRseq s) (u : KernelData) :
    Rseq.areasKept s.external u = true := by
  unfold Rseq.areasKept
  apply List.all_eq_true.mpr
  rintro ⟨tid,t⟩ _
  dsimp only
  cases regAt : t.rseq with
  | none => rfl
  | some reg =>
    cases old : s.external.task? tid with
    | none => rfl
    | some prev => simp [unregistered tid prev old]

/-- The only remaining resume safety check is the stop returned by a saved
wait's handler. A successful handler always returns a safe step, and PID 1's
final pause rejects every packet. -/
theorem resume_safe_of_stops {s : KernelState} {tid : Tid} {answers : List Syscalls.Answer}
    (mi : MachineInv s)
    (stops : ∀ t entry wait, s.external.task? tid = some t → t.phase = .blocked entry wait →
      s.external.current ≠ some tid → (tid = pid1 → wait ≠ .pause) →
      ∀ stop, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .error stop →
        Engine.step P s (.resume tid answers) = Step.Result.ofStop .unsupportedForm stop →
        SafeResult (Step.Result.ofStop .unsupportedForm stop)) :
    SafeResult (Engine.step P s (.resume tid answers)) := by
  by_cases owner : ∃ t entry wait, s.external.task? tid = some t ∧ t.phase = .blocked entry wait
  · obtain ⟨t,entry,wait,found,blocked⟩ := owner
    obtain ⟨_,facts⟩ := mi.procs
    have off := Procs.blocked_off_current facts.tasks found blocked
    by_cases paused : tid = pid1 ∧ wait = .pause
    · obtain ⟨rfl,rfl⟩ := paused
      rw [Cleanup.pid1_pause_reject_resume answers found blocked off (mi.pid1.pid1Quiet.not_pending found)]
      trivial
    · have allowed := stops t entry wait found blocked off (fun init w => paused ⟨init,w⟩)
      generalize executed : Engine.step P s (.resume tid answers) = result
      simp only [Engine.step] at executed
      have guard {c : Prop} [Decidable c] {r : Step.Result}
          (h : (if c then .reject else r) = result) : result = .reject ∨ r = result := by
        split at h <;> first | exact .inl h.symm | exact .inr h
      rcases guard executed with rfl | firstGuard
      · trivial
      rcases guard firstGuard with rfl | secondGuard
      · trivial
      rcases guard secondGuard with rfl | checked
      · trivial
      cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
      | error stop =>
        rw [ran] at checked
        exact checked ▸ allowed stop ran (executed.trans checked.symm)
      | ok r =>
        rw [ran] at checked
        simp only [Rseq.guardTransition, areasKept_of_source mi.childCalls.rseq, ite_true] at checked
        cases checked
        trivial
  · rw [VM.engine_resume_notBlocked tid answers (fun t found e w phase => owner ⟨t,e,w,found,phase⟩)]
    trivial

theorem step_reapExternal (s : KernelState) (pid : ProcessId) :
    Engine.step P s (.reapExternal pid) =
      if (s.external.current.isNone && s.external.notifyingChild.isSome) = true then .reject else
      match s.external.reapExternal pid with
      | some next => .next { s with external := next } []
      | none => .reject := rfl

/-- An external reap is accepted or rejected. -/
theorem reap_safe (s : KernelState) (pid : ProcessId) :
    SafeResult (Engine.step P s (.reapExternal pid)) := by
  rw [step_reapExternal]
  by_cases notifying : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp only [notifying, ↓reduceIte]; trivial
  · simp only [notifying]
    cases s.external.reapExternal pid <;> trivial

/-- With no timerfd, a trigger is rejected. -/
theorem trigger_safe {s : KernelState} (mi : MachineInv s) (file : OpenFileId)
    (answers : List Syscalls.Answer) : SafeResult (Engine.step P s (.trigger file answers)) := by
  rw [VM.engine_trigger_unarmed file answers mi.timers.unarmed]
  trivial

/-- `stepSafe` in the form `SiteCase` asks for, from the named parts. -/
theorem stepSafe_of_parts (run : RunSafe) (schedule : ScheduleSafe) (reply : ReplySafe)
    (resume : ResumeSafe) (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) :
    ∀ {h s d}, NetworkDecision d = false → engineTurn s d = false → StepSafe h s d := by
  intro h s d network turn w inv
  have safe : SafeResult (Engine.step P s d) := by
    cases d with
    | run i => exact run i inv turn
    | schedule t => exact schedule t inv turn
    | reply answers => exact reply answers inv turn
    | resume t answers => exact resume t answers inv turn
    | trigger file answers => exact trigger_safe (machine inv) file answers
    | network _ _ => cases network
    | externalPipeEnd id => exact LinuxLemmas.externalPipeEnd_match (motive := SafeResult) P s id trivial fun _ => rfl
    | reapExternal pid => exact reap_safe s pid
  revert safe
  cases Engine.step P s d <;> simp [SafeResult]

end ProvableZdr.Gate.Proof.Quiet
