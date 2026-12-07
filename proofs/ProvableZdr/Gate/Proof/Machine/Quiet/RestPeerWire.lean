import ProvableZdr.Gate.Proof.Machine.Quiet.RestPeerRun
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWire

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser

/-- A peer instruction leaves PID 1 off the CPU. Its blocked call, held files,
socket peer and readable bytes continue to witness its pending wire transfer. -/
theorem wire_peer_run {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (off : s.external.current ≠ some pid1)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨phase, _, still⟩ := Sub.PhaseWindows.run_other_phase src.machine off step
  have sockets := (KernelFrame.run src.machine step).files.sockets
  have files := (ForkHistory.Pid1FdsEq.TablesOpenEq.run src.machine step).files
  apply wire_off_of_frames inv hist quiet (still off) (peer_run_memory inv src off step).memory files
  · intro file
    simp only [LinuxLemmas.peer_eq]
    change ((do
      let a ← u.external.socketForTarget? file.target
      let .connected remote _ ← a.vsockState? | none
      return (remote.cid.toNat, remote.port.toNat)) : Option (Nat × Nat)) = _
    unfold KernelData.socketForTarget? KernelData.socket?
    rw [sockets]
    rfl
  · intro tu entry wait found now
    rw [found, Option.map_some, now] at phase
    obtain ⟨ts, before, st⟩ := Option.map_eq_some_iff.mp phase.symm
    exact ⟨ts, before, st⟩
  · intro pre issued mode origin
    apply origin.snoc
    · exact fun on => (off on.1).elim
    · intro _ reply
      cases reply
    · intro _
      simp [wireSyscallEntry, off]

end ProvableZdr.Gate.Proof.QuietRest
