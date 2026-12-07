import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketCalls
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketExit
import ProvableZdr.Gate.Proof.Machine.Extra.ExitCleanup
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseTables
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.Proof.Files.DupDispatch

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.Kept

private theorem grew_sockets {k v : KernelData} (growth : KernelFrame.Grows k v) : v.sockets = k.sockets := by
  apply growth.induct_state (A := fun u => u.sockets = k.sockets) rfl
  intro u id a n p _ old
  unfold StackGrowth.grow
  split <;> exact old

private theorem retired_sockets (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (VM.retireExitTask k tid pid).sockets = k.sockets := by
  unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
  repeat' first | rfl | split | dsimp only [Id.run]

/-- A child exit may erase socket rows while releasing its table. Each surviving row has
its original endpoint. Status publication and immediate reaping only update process state. -/
theorem connected_exit {h s u tid task work} (src : ReadSrc h s)
    (cleanup : work.stage = .cleanup → u.sockets = s.external.sockets)
    (release : work.stage = .release → KernelFrame.ExitRelease s.external u tid task work)
    (notify : work.stage = .notify → KernelFrame.ExitNotify s.external u tid task) :
    ConnectedSurvivors s.external u := by
  cases stage : work.stage with
  | cleanup => exact connected_of_sockets (cleanup stage)
  | release =>
    obtain ⟨v, base, events, growth, baseEq, released, _⟩ := release stage
    have mi := src.parts.machine
    have stop := src.parts.stop
    have tables : Extra.KernelStop.ReleaseTables s.external :=
      ⟨stop.files, stop.ownership.1, stop.ownership.2, mi.sockets, mi.pid1.noKvm⟩
    have grown := growth.induct_state (A := Extra.KernelStop.ReleaseTables) tables (by
      intro k id a n p _ old
      unfold StackGrowth.grow
      split <;> exact old.frame rfl rfl rfl rfl)
    have tablesBase : Extra.KernelStop.ReleaseTables base := by
      rw [baseEq]
      exact grown.frame rfl rfl rfl rfl
    have rows := (Extra.KernelStop.release_departed_files tablesBase released).sockets
    subst base
    apply connected_of_survivors
    intro id sock found
    have earlier : v.socket? id = some sock := rows id sock found
    simpa only [KernelData.socket?, grew_sockets growth] using earlier
  | notify =>
    obtain ⟨v, status, reported, growth, _, same | same⟩ := notify stage
    all_goals
      apply connected_of_sockets
      rw [same]
      exact (retired_sockets v tid task.process).trans (grew_sockets growth)

def framedSocketCalls : List Nat := [2, 3, 33, 34]

/-- Socket rows after the ordinary open and pause paths, and the release paths of close and dup2. -/
theorem connected_fd_call {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ framedSocketCalls)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ConnectedSurvivors s.external r.kernel := by
  simp only [framedSocketCalls, List.mem_cons, List.not_mem_nil, or_false] at number
  rcases number with n | n | n | n
  · exact connected_of_sockets (Files.open_dispatch_process_tables
      ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)).2.1
  · exact connected_of_survivors (Files.close_dispatch_survivors mi.sockets
      ((BitVec.eq_of_toNat_eq (y := 3#64) n) ▸ ran))
  · exact connected_of_survivors (Files.dup2_dispatch mi.sockets
      ((BitVec.eq_of_toNat_eq (y := 33#64) n) ▸ ran)).1.survivors
  · apply connected_of_sockets
    rw [(KernelFrame.pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    rfl

/-- Neither the boot socket allocation nor the boot connect can be a pending syscall in
the active record loop. The child syscall census excludes both numbers as well. -/
private theorem no_socket_setup {h s tid} (mi : MachineInv s) (on : OnRow h s)
    (call : KernelData.PendingSyscall s.external tid) :
    (Engine.syscallNumber call.entry.context).toNat ∉ [41, 42] := by
  intro setup
  by_cases parent : tid = pid1
  · subst tid
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    have member := SessionRbxParts.saved_row mi found (.inl phase)
    have outside : ∀ z ∈ Coverage.syscallRows, z.2 ∈ [41,42] → ReleasePC.reached z.1 = true ∧
        ∀ p ∈ row.live ++ row.anchors, ¬ (p.lo ≤ z.1 ∧ z.1 ≤ p.hi) := by decide +kernel
    obtain ⟨measured, apart⟩ := outside _ member setup
    obtain ⟨p, live, lo, hi, _⟩ := on _ (.inr ⟨_, _, found, .inl phase, rfl⟩) measured
    exact apart p live ⟨lo, hi⟩
  · have disjoint : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∉ [41,42] := by decide +kernel
    exact disjoint _ (mi.childCalls.pending_number parent call) setup

/-- The remaining raw replies are scalar/vector I/O and execve. -/
def remainingPeerCalls : List Nat := [0, 1, 19, 20, 59]

private theorem split_numbers : ∀ n ∈ childReplyNumbers,
    n ∈ framedSocketCalls ∨ n ∈ SocketTableFrame.numbers ∨ n ∈ [41,42] ∨ n = 231 ∨ n ∈ remainingPeerCalls := by
  decide +kernel

/-- Peer preservation on a reply reduces to its dispatched syscall. Full exit and completion
stages, the serving issue census and the ordinary socket-table frames are discharged here. -/
theorem connected_reply {h s w u answers es} (inv : Invariant installed h s w) (src : ReadSrc h s) (on : OnRow h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (remaining : ∀ {tid r}, ∀ call : KernelData.PendingSyscall s.external tid,
      s.external.pendingSyscall? tid = some call → (Engine.syscallNumber call.entry.context).toNat ∈ remainingPeerCalls →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      ConnectedSurvivors s.external r.kernel) : ConnectedSurvivors s.external u.external := by
  cases KernelFrame.reply src.parts.machine step with
  | syscall call r pending ran _ allowed _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    have sockets := congrArg KernelData.sockets stored.fields
    apply ConnectedSurvivors.finish (m := r.kernel) _ sockets
    rcases split_numbers _ allowed with fd | fixed | setup | group | rest
    · exact connected_fd_call src.parts.machine call fd ran
    · exact connected_of_sockets (SocketTableFrame.raw inv src.parts.machine call fixed ran)
    · exact (no_socket_setup src.parts.machine on call setup).elim
    · exact connected_of_survivors (SocketExit.dispatch src.parts.machine call
        (BitVec.eq_of_toNat_eq (y := 231#64) group) ran)
    · exact remaining call pending rest ran
  | exit r current found phase ran _ _ release notify stored _ _ _ =>
    apply connected_exit src _ release notify
    intro stage
    obtain ⟨_, _, _, _, body⟩ := Extra.KernelStop.cleanup_outcome (answers := answers)
      inv src.parts.stop src.parts.machine current found phase stage
    have sockets := congrArg KernelData.sockets stored.fields
    simp only [Syscalls.runOutcome, body] at ran
    cases answers <;> cases ran
    exact sockets
  | start _ found phase _ _ _ _ _ _ _ _ _ _ => exact (src.parts.prefixData.noStarting _ _ _ _ found phase).elim

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
