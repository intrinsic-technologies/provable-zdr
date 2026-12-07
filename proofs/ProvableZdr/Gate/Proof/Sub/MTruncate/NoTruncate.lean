import ProvableZdr.Gate.Proof.Sub.MTruncate.Terminal
import ProvableZdr.Gate.Proof.ChildLifetime
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Contracts.Launch.ExecMetadata
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import LinuxUserProofs.Process.FileEndPair

/-! PID 1's truncating open ends the session's forks.

The truncating `open("/m", O_WRONLY|O_TRUNC|O_CLOEXEC)` completes with a result, so the monitor
observes it, its session phase becomes terminal, and the monitor rejects every later PID-1 fork.
`Sub/MTruncate/Gone.lean` uses this for the physical reap order. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open Launch

/-- A completed PID-1 `open` reply returns to user mode, so the edge records its result. -/
theorem open_reply_result {h s w u answers es c}
    (inv : Invariant installed h s w)
    (ran : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) :
    ∃ n, c.result = some n := by
  obtain ⟨r,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process ran seen pid
  rw [nr] at dispatch
  obtain ⟨tasks,_,_,_,value,out⟩ := Files.open_dispatch_process_tables dispatch
  have current : s.external.current = some pid1 :=
    (Files.actor_of_call seen).trans (congrArg some pid)
  cases pending : s.external.pendingSyscall? pid1 with
  | none => simp [Edge.call,current,pending] at seen
  | some call =>
    have quiet : (r.kernel.task? pid1).all (fun t => !t.signalPending) := by
      cases found : r.kernel.task? pid1 with
      | none => rfl
      | some t =>
        have old : s.external.task? pid1 = some t := by
          simpa only [KernelData.task?,tasks] using found
        simp [inv.endpoint.pid1Quiet.not_pending old]
    have observed := reply_quiet_call_result (answers := answers) pending out quiet complete
    rw [seen] at observed
    cases observed
    exact ⟨_, rfl⟩

/-- From a completed PID-1 truncating open onwards, including that edge, no PID-1 fork
completes. -/
theorem truncate_no_later_fork {h : List Edge} {s : KernelState} {w : Cursor} {k : Nat} {e : Edge}
    {c : Call}
    (inv : Invariant installed h s w)
    (at_ : h[k]? = some e) (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (flags : c.args.arg2 = 0x80201) (answers : List Syscalls.Answer) (reply : e.decision = .reply answers) :
    ∀ x ∈ h.drop k, ∀ c' n', x.call = some c' → c'.tid = pid1 → c'.nr = 57 →
      c'.result = some n' → False := by
  have mem : e ∈ h := List.mem_of_getElem? at_
  have step := reached_edge_step inv.reached mem
  obtain ⟨prior,source⟩ := inv.prefix k e at_
  obtain ⟨s',d,u,es⟩ := e
  change d = .reply answers at reply
  subst d
  obtain ⟨n,result⟩ := open_reply_result source step call pid nr
  have hv := inv.endpoint.monitor
  have hsq : ∀ j < h.length, Send82Quiet (monAt installed (h.take j)) :=
    fun j hj => send82Quiet_of_invariant inv j (Nat.le_of_lt hj)
  have later : ∀ x ∈ h.drop k, ∀ c' n', x.call = some c' → c'.tid = pid1 → c'.nr = 57 →
      c'.result = some n' → False := by
    intro x member c' n' call' pid' nr' result'
    obtain ⟨i,found⟩ := List.getElem?_of_mem member
    rw [List.getElem?_drop] at found
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · rw [Nat.add_zero, at_] at found
      cases found
      rw [call] at call'
      cases call'
      omega
    · exact no_fork_after_truncate hv hsq at_ call pid nr flags result (by omega) found call' pid'
        nr' result'
  exact later

end ProvableZdr.Gate.Proof.Sub.MTruncate
