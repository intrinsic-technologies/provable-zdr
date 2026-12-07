import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.VsockReceive

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Quiet.Handlers.Walk

private theorem broken {c last : Context} {out} (n : Nat) (flags : BitVec 32)
    (run : (Socket.Stream.brokenPipe n flags).run c = .ok (out,last)) (alive : out ≠ .exits) :
    PipeEdit c.kernel last.kernel := by
  unfold Socket.Stream.brokenPipe at run
  split at run
  · obtain ⟨tid,c1,cur,rest1⟩ := Walk.run_bind_ok run
    obtain ⟨rfl,on⟩ := run_getCurrent cur
    obtain ⟨task,c2,found,rest2⟩ := Walk.run_bind_ok rest1
    obtain ⟨rfl,_⟩ := run_getCurrentTask found
    obtain ⟨sent,mid,sig,tail⟩ := Walk.run_bind_ok rest2
    have edit := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
      ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.PipeEdit.signal) task on sig
    cases sent <;> cases tail <;> first | contradiction | exact edit.resolve_left (by simp)
  · cases run; exact .refl _

local macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| exact neutral (TransferFrame.refl _))
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.VsockReceive
        ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame.setConnected) _ _ _)
    | with_reducible exact Walk.From.of_act ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.VsockReceive
        ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame.blocked) _ _))

set_option maxHeartbeats 2200000 in
theorem send {c last : Context} {out f id} (it : SocketTransfer)
    (file : c.kernel.openFiles.openFiles.get? it.file = some f) (target : f.target = .socket id)
    (run : (Socket.Vsock.send it).run c = .ok (out,last)) (alive : out ≠ .exits) :
    VsockFrame id c.kernel last.kernel := by
  unfold Socket.Vsock.send at run
  obtain ⟨⟨watched,sock,state⟩,m,held,tail⟩ := Walk.run_bind_ok run
  obtain ⟨rfl,rfl⟩ := held_run file target held
  dsimp only at tail
  cases state <;> try (cases tail; exact neutral (.refl _))
  -- lean-x86: `let .connected peer q := state | …` is a match left after `cases`.
  try dsimp only at tail
  split at tail
  · exact neutral (broken _ _ tail alive).transferFrame
  · apply Walk.Act.of_from (R := VsockFrame watched) _ tail
    intro k
    repeat' jwalk

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame
