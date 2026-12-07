import ProvableZdr.Gate.Proof.Files.SocketRelease

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket

private theorem modified {k : KernelData} (id : SocketId) (f : LinuxUser.Socket → LinuxUser.Socket)
    (old : OnlyVsockSockets k) (keeps : ∀ sock, VsockProtocol sock → VsockProtocol (f sock)) :
    OnlyVsockSockets (k.modifySocket id f) := by
  intro other sock found
  change (k.sockets.sockets.modify id f)[other]? = some sock at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · obtain ⟨prev,was,rfl⟩ := Option.map_eq_some_iff.mp found
    exact keeps prev (old id prev was)
  · exact old other sock found

local macro "vsockSetState" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.setState))

/-- This is the setter used by AF_VSOCK send, receive, connect and their
continuations when they change queue contents, credit or connection state. -/
theorem vsock_set_state {ctx next : Context} {id st v} (old : OnlyVsockSockets ctx.kernel)
    (ran : (vsockSetState id st).run ctx = .ok (v,next)) : OnlyVsockSockets next.kernel := by
  cases ran
  exact modified id _ old (fun _ _ => ⟨st,rfl⟩)

/-- Every socket in the model is an AF_VSOCK socket (the inet and unix families are gone). -/
theorem only_vsock_sockets (k : KernelData) : OnlyVsockSockets k := by
  intro id sock found
  cases h : sock.protocolState
  exact ⟨_, h⟩

/-- If a held descriptor actually resolves to a socket on a VSOCK-only table,
the transfer dispatcher takes its VSOCK arm. -/
theorem held_socket_protocol {ctx next : Context} {file id sock} (old : OnlyVsockSockets ctx.kernel)
    (ran : (heldSocket file).run ctx = .ok ((id,sock),next)) :
    next = ctx ∧ VsockProtocol sock := by
  unfold heldSocket at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  split at ran <;> try contradiction
  rename_i present found
  cases ran
  exact ⟨rfl,old _ _ found⟩

end ProvableZdr.Gate.Proof.Files
