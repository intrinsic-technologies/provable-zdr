import ProvableZdr.Gate.LinuxLemmas.Execve

/-!
# The peer order of `execve`'s de-threading only reads answers (lean-x86)

A caller with live peers queues their exits and, unless it yields (`Exit.YieldChoice.read`), runs
`runPeerSchedule`. When a peer's cleanup writes, the schedule now reads the cleanup order with the
public `PeerOrderChoice.read` (one answer naming a remaining peer for each peer but the last), in
place of the old private `peerOrder` loop. That read only reads: `Reads.peerOrder`.

The walks of `Execve.execute` for an arbitrary caller (`Files.MetadataSyscalls`,
`Files.RefSyscalls`) use it through their `Action.of_reads`.
-/

namespace ProvableZdr.Gate.LinuxLemmas.Execve
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs

/-- The private recursion behind `PeerOrderChoice.read` only reads answers. -/
theorem Reads.peerOrderFrom (peers : List Tid) (count : Nat) :
    ∀ (ordered remaining : List Tid) (permutes : (ordered.reverse ++ remaining).Perm peers),
      Reads ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom)
        peers count ordered remaining permutes) := by
  induction count with
  | zero =>
    intro ordered remaining permutes
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
        `LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom))))
    exact Reads.ret _
  | succ count ih =>
    intro ordered remaining permutes
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
        `LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom))))
    refine Reads.bind Reads.answer (fun answer => ?_)
    repeat' first
      | exact ih _ _ _
      | with_reducible apply Reads.ret
      | with_reducible apply Reads.stop
      | with_reducible refine Reads.bind ?_ (fun _ => ?_)
      | (try dsimp only) <;> split

/-- `PeerOrderChoice.read` only reads answers. -/
theorem Reads.peerOrder (peers : List Tid) :
    Reads (LinuxUser.Syscalls.Execve.PeerOrderChoice.read peers) := by
  unfold LinuxUser.Syscalls.Execve.PeerOrderChoice.read
  exact Reads.peerOrderFrom peers _ _ _ _

end ProvableZdr.Gate.LinuxLemmas.Execve
