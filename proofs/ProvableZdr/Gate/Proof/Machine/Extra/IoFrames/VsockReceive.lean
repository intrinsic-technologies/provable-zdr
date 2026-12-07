import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.VsockFrame
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadOperations

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Quiet.Handlers.Walk

expose_eqn LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held as held_def

theorem held_run {c m : Context} {fd id sock state f watched}
    (file : c.kernel.openFiles.openFiles.get? fd = some f) (target : f.target = .socket watched)
    (run : ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) fd).run c =
      .ok ((id,sock,state),m)) : m = c ∧ id = watched := by
  rw [held_def] at run
  unfold Socket.heldSocket at run
  simp only [StateT.run_bind,StateT.run_get,pure_bind,file,target,OpenTarget.testSocket] at run
  cases row : c.kernel.socket? watched with
  | none =>
    rw [row] at run
    contradiction
  | some old =>
    cases kind : old.protocolState <;> simp only [row,StateT.run_pure,pure_bind,kind] at run
    all_goals first | contradiction | (cases run; exact ⟨rfl,rfl⟩)

private theorem scatter (id bs bytes count) :
    Walk.Act (VsockFrame id) (LinuxUser.Syscalls.Files.scatterWithCount bs bytes count) :=
  fun run => neutral ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadOperations
    ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadOperations.scatter) _ _ _ run)

private theorem blocked (id w) : Walk.Act (VsockFrame id) (block w) :=
  fun run => neutral (((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
    ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.PipeEdit.blockRun) w run).transferFrame)

private theorem setConnected (id peer q) : Walk.Act (VsockFrame id)
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id (.connected peer q)) := by
  rintro c _ _ ⟨⟩
  exact connected _ _ _

local macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| exact neutral (TransferFrame.refl _))
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (scatter _ _ _ _)
    | with_reducible exact Walk.From.of_act (setConnected _ _ _)
    | with_reducible exact Walk.From.of_act (blocked _ _))

set_option maxHeartbeats 1800000 in
theorem receive {c last : Context} {out f id} (iter : SocketTransfer) (resuming : Bool)
    (file : c.kernel.openFiles.openFiles.get? iter.file = some f) (target : f.target = .socket id)
    (run : (Socket.Vsock.receive iter resuming).run c = .ok (out,last)) : VsockFrame id c.kernel last.kernel := by
  unfold Socket.Vsock.receive at run
  obtain ⟨⟨watched,sock,state⟩,m,held,tail⟩ := Walk.run_bind_ok run
  obtain ⟨rfl,rfl⟩ := held_run file target held
  apply Walk.Act.of_from (R := VsockFrame watched) _ tail
  intro k
  repeat' jwalk

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame
