import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.KernelEffects
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents
import ProvableZdr.Gate.Proof.Machine.PrefixCore

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The observations of a raw handler, before the return to user mode. -/
def QuietResult (s : KernelState) (r : Syscalls.Result) : Prop :=
  r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests

private theorem replyFrame {s u tid answers es} (mi : MachineInv s)
    (settled : NoStarting s.external) (selected : s.external.current = some tid)
    (actual : Engine.step P s (.reply answers) = .next u es)
    (syscall : ∀ (call : KernelData.PendingSyscall s.external tid) r,
      s.external.pendingSyscall? tid = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
        answers (Engine.cpuInfo P) = .ok r → QuietResult s r)
    (exit : ∀ task work r, s.external.task? tid = some task → task.phase = .exiting work →
      Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r → QuietResult s r) :
    ChildFrame ⟨s,.reply answers,u,es⟩ := by
  have edge : KernelFrame.Reply s u answers es := KernelFrame.accepted mi actual
  have finish (r : Syscalls.Result) (quiet : QuietResult s r) (events : es = r.events)
      (stored : KernelFrame.Stored r.kernel u.external) : ChildFrame ⟨s,.reply answers,u,es⟩ := by
    have log := congrArg (fun k : KernelData => k.drivers.nsmRequests) stored.fields
    exact .other (events ▸ quiet.1) (log.trans quiet.2)
  cases edge with
  | syscall call r pending raw done_ _ _ ready noRestore _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    cases Option.some.inj (selected.symm.trans call.selected)
    exact finish r (syscall call r pending raw) (completionEvents ready noRestore done_) stored
  | exit r cur row phase raw done_ departs _ _ stored _ noRestore _ =>
    cases Option.some.inj (selected.symm.trans cur)
    exact finish r (exit _ _ r row phase raw) (completionEvents
      (departs.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)) noRestore.1 done_) stored
  | start _ row phase _ _ _ _ _ _ _ _ _ _ =>
    exact (settled _ _ _ _ row phase).elim

/-- Accepted engine decisions reduce to the two raw kernel operations at a reply. The
source prefix rules out a blocked engine resume, and the scheduler preserves both logs. -/
theorem frameOfTurn {h s d u es} (mi : MachineInv s) (held : EngineReplay h s)
    (settled : NoStarting s.external) (safe : Llama2c.PrefixConfined engineElf) (turn : engineTurn s d = true)
    (actual : Engine.step P s d = .next u es)
    (syscall : ∀ {tid answers}, d = .reply answers → EngineAt s tid →
      ∀ (call : KernelData.PendingSyscall s.external tid) r, s.external.pendingSyscall? tid = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r → QuietResult s r)
    (exit : ∀ {tid answers}, d = .reply answers → EngineAt s tid → s.external.current = some tid →
      ∀ task work r, s.external.task? tid = some task → task.phase = .exiting work →
      Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r → QuietResult s r) :
    ChildFrame ⟨s,d,u,es⟩ := by
  cases d with
  | run i =>
    cases cur : s.external.current with
    | none => simp [engineTurn,actor,cur] at turn
    | some tid =>
      have atEngine : EngineAt s tid := by simpa [EngineAt,engineTurn,actor,cur] using turn
      exact runFrame mi atEngine.1 cur actual
  | reply answers =>
    cases cur : s.external.current with
    | none => simp [engineTurn,actor,cur] at turn
    | some tid =>
      have atEngine : EngineAt s tid := by simpa [EngineAt,engineTurn,actor,cur] using turn
      exact replyFrame mi settled cur actual (syscall rfl atEngine) (exit rfl atEngine cur)
  | resume tid answers =>
    have atEngine : EngineAt s tid := by simpa [EngineAt,engineTurn,actor] using turn
    rw [held.rejectResume safe atEngine.1 atEngine.2] at actual
    contradiction
  | schedule _ => exact scheduleFrame mi actual
  | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => simp [engineTurn,actor] at turn

end ProvableZdr.Gate.Proof.Extra.EngineReplay
