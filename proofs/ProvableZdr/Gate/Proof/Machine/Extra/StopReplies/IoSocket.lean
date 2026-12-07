import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.IoPipe
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.SocketSendBody

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open IoFrames Quiet.Handlers Quiet.Handlers.Walk

private theorem stream {c last : Context} (n : Nat) (flags : BitVec 32) (ready : Files.DeliveryReady c.kernel)
    (run : (Socket.Stream.brokenPipe n flags).run c = .ok (.exits,last)) : Staged c.kernel last.kernel := by
  unfold Socket.Stream.brokenPipe at run
  split at run
  · obtain ⟨tid,c1,cur,t1⟩ := Walk.run_bind_ok run
    obtain ⟨rfl,_⟩ := run_getCurrent cur
    obtain ⟨task,c2,found,t2⟩ := Walk.run_bind_ok t1
    obtain ⟨rfl,_⟩ := run_getCurrentTask found
    obtain ⟨sent,mid,sig,tail⟩ := Walk.run_bind_ok t2
    cases sent <;> cases tail
    exact signal ready sig
  · cases run

local macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| exact VsockFrame.neutral (TransferFrame.refl _))
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.VsockReceive
        ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame.setConnected) _ _ _)
    | with_reducible exact Walk.From.of_act ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.VsockReceive
        ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame.blocked) _ _))

set_option maxHeartbeats 2200000 in
private theorem vsock {c last : Context} {f id tid} (it : SocketTransfer)
    (file : c.kernel.openFiles.openFiles.get? it.file = some f) (target : f.target = .socket id)
    (ready : Files.DeliveryReady c.kernel) (sel : c.kernel.current = some tid) (idle : last.kernel.current = none)
    (run : (Socket.Vsock.send it).run c = .ok (.exits,last)) : Staged c.kernel last.kernel := by
  unfold Socket.Vsock.send at run
  obtain ⟨⟨watched,sock,state⟩,m,held,tail⟩ := Walk.run_bind_ok run
  obtain ⟨rfl,rfl⟩ := VsockFrame.held_run file target held
  dsimp only at tail
  cases state <;> try (cases tail; done)
  -- lean-x86: `let .connected peer q := state | …` is a match left after `cases`.
  try dsimp only at tail
  split at tail
  · first
      | exact stream _ _ ready tail
      | (obtain ⟨out,mid,broke,done_⟩ := Walk.run_bind_ok tail
         cases done_
         exact stream _ _ ready broke)
  · have frame : VsockFrame watched m.kernel last.kernel := by
      apply Walk.Act.of_from (R := VsockFrame watched) _ tail
      intro k
      repeat' jwalk
    rw [frame.rows.current,sel] at idle
    contradiction

theorem socket {c last : Context} {f id tid} (it : SocketTransfer)
    (only : OnlyVsockSockets c.kernel) (file : c.kernel.openFiles.openFiles.get? it.file = some f)
    (target : f.target = .socket id) (ready : Files.DeliveryReady c.kernel) (sel : c.kernel.current = some tid)
    (idle : last.kernel.current = none) (run : (Socket.Transfer.send it).run c = .ok (.exits,last)) :
    Staged c.kernel last.kernel := by
  unfold Socket.Transfer.send at run
  obtain ⟨⟨watched,sock⟩,mid,held,tail⟩ := Walk.run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol only held
  dsimp only at tail
  try simp only [kind] at tail
  repeat' first
    | exact vsock it file target ready sel idle tail
    | (obtain ⟨u,c1,checked,tail⟩ := Walk.run_bind_ok tail; split at checked <;> cases checked; exact vsock it file target ready sel idle tail)
    | (split at tail <;> first | (cases tail; done) | skip)

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
