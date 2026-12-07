import LinuxUserProofs.Process.WaitFrame
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectResume
import ProvableZdr.Gate.Proof.Machine.Extra.WaitScan
import ProvableZdr.Gate.Proof.Machine.Quiet.StepSafe
import ProvableZdr.Gate.Proof.Machine.CallPolicySendOrigin
import ProvableZdr.Gate.Contracts.Boot.Replies
import ProvableZdr.Gate.Contracts.Launch.ForkPauseResume
import ProvableZdr.Gate.Contracts.Launch.ForkInterruptResume
import ProvableZdr.Gate.Contracts.Reply.SleepChoices
import ProvableZdr.Gate.Proof.CrossTask

/-! Blocked retry cases and positive wait4 evidence. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Extra.KernelStop
open LinuxUser.Syscalls

/-- A normal retry with no matching child takes no answers. The outer runner rejects
surplus answers even if the saved output pointers are unusable. -/
theorem waitStopNoChildren {k : KernelData} {task entry addr usage answers cpu stop target}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.child target addr usage))
    (off : k.current ≠ some pid1) (normal : answers.head? ≠ some .interrupt)
    (clean : VM.NoKvm k)
    (empty : let calling := {k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}
      ((match target with
        | .any => calling.processes.toList
        | .pid id => ((calling.process? id.toProcessId).map fun p => (id.toProcessId, p)).toList
        | .stalePid => []).filter (fun (p : ProcessId × LinuxUser.Process) => calling.parentProcess? p.2 == some task.process)) = [])
    (raw : Syscalls.run k answers (resume pid1) cpu = .error stop) : Boot.QuietStop stop := by

  have scan := empty_scan_run (cpu := cpu) found blocked off normal clean empty
  simp only [Syscalls.run, runOutcome, StateT.run_map, scan] at raw
  cases answers <;> cases raw
  exact .input _

end Extra.KernelStop

open LinuxUser.Syscalls in
/-- A scan for a live child reblocks without consuming a normal packet. Any surplus answers
are rejected by the outer runner. -/
private theorem liveWaitStop {k : KernelData} {task entry child addr usage proc answers cpu stop}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.child (.pid child) addr usage))
    (off : k.current ≠ some pid1) (quiet : task.signalPending = false)
    (group : k.process? child.toProcessId = some proc) (parent : proc.parentThread = some pid1)
    (live : proc.exitStatus = none) (normal : answers.head? ≠ some .interrupt)
    (raw : Syscalls.run k answers (resume pid1) cpu = .error stop) : Boot.QuietStop stop := by

  have scan := Extra.KernelStop.live_scan_run (cpu := cpu) found blocked off quiet group parent live normal
  simp only [Syscalls.run, runOutcome, StateT.run_map, scan] at raw
  cases answers <;> cases raw
  exact .input _

/-- Transfer retries require the live descriptions, admissible buffers and socket
errors of the blocked source. -/
def resumeSafe.TransferStop (h : List Edge) (s : KernelState) (tid : Tid) (task : Task)
    (entry : SyscallEntry) (wait : Wait) (answers : List Syscalls.Answer) (stop : Syscalls.Stop) : Prop :=
  Extra.KernelStop h s → Extra.KernelStop.waitArgs s tid task entry wait →
    Extra.KernelStop.retainedFile s.external wait → Extra.KernelStop.resetError s.external wait →
    (CallPolicy.PipeTransferWait wait ∨ ∃ v, wait = .socket (.vsock v)) →
    (answers.head? = some .interrupt → task.signalPending = true) →
    Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .error stop → Boot.QuietStop stop

/-- The remaining exact-PID retry found a child of namespace init with a published exit status. -/
def resumeSafe.Wait4Stop (s : KernelState) (task : Task) (entry : SyscallEntry)
    (child : Tid) (addr usage : BitVec 64) (answers : List Syscalls.Answer) (stop : Syscalls.Stop) : Prop :=
  Extra.KernelStop.waitArgs s pid1 task entry (.child (.pid child) addr usage) →
    answers.head? ≠ some .interrupt →
    (∀ (p : Process) (status : ExitStatus), s.external.process? child.toProcessId = some p →
      p.parentThread = some pid1 → p.exitStatus = some status →
      Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .error stop → Boot.QuietStop stop)

/-- `resumeSafe`, case: resuming a blocked, non-current task whose syscall resumption stops. -/
theorem resumeStopped_of_source {h : List Edge} {s : KernelState} {w : Cursor} {tid : Tid}
    {answers : List Syscalls.Answer} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (turn : engineTurn s (.resume tid answers) = false) (task : LinuxUser.Task) (entry : SyscallEntry)
    (wait : Wait) (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (off : s.external.current ≠ some tid) (pause : tid = pid1 → wait ≠ .pause) (stop : Syscalls.Stop)
    (raw : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .error stop)
    (reached : Engine.step P s (.resume tid answers) = .ofStop .unsupportedForm stop) :
    (transfer : resumeSafe.TransferStop h s tid task entry wait answers stop) →
    (∀ child addr usage, tid = pid1 → wait = .child (.pid child) addr usage →
      resumeSafe.Wait4Stop s task entry child addr usage answers stop) →
    Quiet.SafeResult (.ofStop .unsupportedForm stop) := by
  intro transfer wait4
  have scope : tid = pid1 ∨ childExecutable s tid ≠ some 4 := by
    by_cases parent : tid = pid1
    · exact .inl parent
    · right
      intro engine
      simp [engineTurn, actor, childExecutable, parent] at engine turn
      simp_all
  obtain ⟨args, reset, -⟩ := src.extra.stop.blocked _ _ _ _ found blocked scope
  have preExec (child : tid ≠ pid1) := Extra.ChildTrack.childWait_of_blocked src.extra.childTrack
    inv.endpoint.refined.lifetime.domain child (scope.resolve_left child) found blocked
  have held := src.extra.stop.held _ _ _ found (show task.heldWait = some wait by simp [Task.heldWait, blocked])
  have transferStop := fun kinds signal => transfer src.extra.stop args held reset kinds signal raw
  have fromStop (ok : Boot.QuietStop stop) : Quiet.SafeResult (.ofStop .unsupportedForm stop) := by
    cases ok <;> trivial
  have safeIfRejected (h : Engine.step P s (.resume tid answers) = .reject) :
      Quiet.SafeResult (.ofStop .unsupportedForm stop) := by
    rw [← reached, h]
    trivial
  by_cases paused : wait = .pause
  · subst wait
    cases sig : task.signalPending with
    | true =>
      have call := pause_resume_signalled answers (Engine.cpuInfo P) found blocked off sig inv.endpoint.noKvm
      simp only [Syscalls.run, Syscalls.runOutcome, StateT.run_map, call] at raw
      cases answers <;> cases raw
      trivial
    | false =>
      let ctx : Syscalls.Context := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩
      let body := Syscalls.withDriverReleaseOnCompletion tid (Syscalls.resumeStep tid)
      have refused : body.run {ctx with failedGrowths := some []} = .error (.input .invalid) := by
        simp [ctx, body, Syscalls.withDriverReleaseOnCompletion, Syscalls.resumeStep, Syscalls.waitOperations,
          found, blocked, off, sig, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, Except.bind, Except.pure,
          throw, throwThe, MonadExceptOf.throw, StateT.lift]
      have failed := VM.growingStacks_run_error body ctx _ refused (by intro _ _ _ _ h; cases h)
      change Syscalls.run _ _ (Syscalls.growingStacks body) _ = _ at raw
      simp only [Syscalls.run, Syscalls.runOutcome, StateT.run_map] at raw
      unfold ctx at failed
      rw [failed] at raw
      cases raw
      trivial
  obtain ⟨_, facts⟩ := src.machine.procs
  have allowed := facts.waits tid task entry wait found blocked
  have handler : ∃ op, (Syscalls.waitOperations tid task entry wait).interrupt = some op := by
    cases wait <;> first | contradiction | exact ⟨_, rfl⟩ | skip
    case socket socket =>
      cases socket <;> try contradiction
      rename_i v
      cases v <;> exact ⟨_, rfl⟩
  by_cases signal : answers.head? = some .interrupt → task.signalPending = true
  · by_cases parent : tid = pid1
    · subst tid
      have normal : answers.head? ≠ some .interrupt := by
        intro packet
        simpa [inv.endpoint.pid1Quiet.not_pending found] using signal packet
      by_cases pipe : CallPolicy.PipeTransferWait wait
      · exact fromStop (transferStop (.inl pipe) signal)
      cases wait <;> try contradiction
      all_goals try exact (pipe True.intro).elim
      case child target addr usage =>
        rcases args.2.2.2.2.2.2 with ⟨child, -, -, -, rfl | rfl⟩
        · cases group : s.external.process? child.toProcessId with
          | none =>
            apply fromStop (Extra.KernelStop.waitStopNoChildren found blocked off normal inv.endpoint.noKvm _ raw)
            simp [show (({s.external with current := some pid1}).setTask pid1
              {task with phase := .syscall entry}).process? child.toProcessId = none from group]
          | some proc =>
            by_cases self : child.toProcessId = .namespaceInit
            · have noParent := facts.initParent proc (self ▸ group)
              apply fromStop (Extra.KernelStop.waitStopNoChildren found blocked off normal inv.endpoint.noKvm _ raw)
              simp [show (({s.external with current := some pid1}).setTask pid1
                {task with phase := .syscall entry}).process? child.toProcessId = some proc from group,
                KernelData.parentProcess?, noParent]
            · have owner := facts.parents _ _ group self
              cases status : proc.exitStatus with
              | none =>
                exact fromStop (liveWaitStop found blocked off (inv.endpoint.pid1Quiet.not_pending found)
                  group owner status normal raw)
              | some code => exact fromStop (wait4 child addr usage rfl rfl args normal proc code group owner status raw)
        · exact fromStop (Extra.KernelStop.waitStopNoChildren found blocked off normal
            inv.endpoint.noKvm (by rfl) raw)
      case sleep timer =>
        rcases Contracts.Reply.release_sleep_choices (answers := answers) inv found blocked off with h | ⟨u,h⟩
        · exact safeIfRejected h
        · rw [← reached, h]; trivial
      case socket socket =>
        cases socket <;> try contradiction
        rename_i vsock
        cases vsock with
        | connect f => exact fromStop (Extra.KernelStop.connect_stop_of_field inv src.extra.stop found blocked off normal raw)
        | send it | receive it => exact fromStop (transferStop (.inr ⟨_, rfl⟩) signal)
    · rcases preExec parent with ⟨_, h⟩ | ⟨_, _, _, _, _, rfl⟩
      · exact (paused h).elim
      · exact fromStop (transferStop (Or.inl True.intro) signal)
  · obtain ⟨packet, quiet⟩ := Classical.not_imp.mp signal
    obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp packet
    obtain ⟨op, interrupt⟩ := handler
    exact safeIfRejected (quiet_interruptible_resume_reject rest found blocked off
      (Bool.eq_false_iff.mpr quiet) interrupt)

end ProvableZdr.Gate.Proof
