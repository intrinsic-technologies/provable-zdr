import ProvableZdr.Gate.Proof.Machine.Extra.SocketOwnership
import ProvableZdr.Gate.Proof.Machine.Extra.SocketInstallWait
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Transfers
open LinuxUser.Syscalls.Files

private def Tables (k : KernelData) : Prop :=
  usableFiles k ∧ SocketOwnership k ∧ SocketIdsBelowNext k ∧ VM.NoKvm k

private theorem allocated {k : KernelData} (h : Tables k) (sock : LinuxUser.Socket)
    (table : FileTableId) (fd : DescriptorNumber) (status : BitVec 32) (flag : Bool) :
    let mid := {k with sockets := (k.sockets.allocate sock).2}
    Tables (mid.installOpenFile table fd {target := .socket k.sockets.nextSocket,offset := 0,status} flag) := by
  let mid := {k with sockets := (k.sockets.allocate sock).2}
  let opened : OpenFile := {target := .socket k.sockets.nextSocket,offset := 0,status}
  let u := mid.installOpenFile table fd opened flag
  change Tables u
  have rows {id f} (hit : u.openFiles.openFiles.get? id = some f) :
      f = opened ∨ k.openFiles.openFiles.get? id = some f := by
    change (k.openFiles.openFiles.insert mid.freshOpenFile opened)[id]? = some f at hit
    by_cases eq : mid.freshOpenFile = id
    · subst id
      exact .inl (Option.some.inj (by simpa using hit : some opened = some f)).symm
    · exact .inr (by simpa [Std.TreeMap.getElem?_insert,eq] using hit)
  have sockets {id : SocketId} (old : (k.socket? id).isSome = true) : (u.socket? id).isSome = true := by
    change ((k.sockets.sockets.insert k.sockets.nextSocket sock)[id]?).isSome = true
    by_cases eq : k.sockets.nextSocket = id
    · subst id; simp
    · change (k.sockets.sockets[id]?).isSome = true at old
      simpa [Std.TreeMap.getElem?_insert,eq] using old
  have owners := socket_install_ownership h.1 h.2.1 h.2.2.1 sock table fd opened flag rfl
  refine ⟨?_,owners.1,owners.2,?_,h.2.2.2.vms⟩
  · intro id f hit
    rcases rows hit with rfl | old
    · change ((k.sockets.sockets.insert k.sockets.nextSocket sock)[k.sockets.nextSocket]?).isSome = true
      simp
    · have prior := h.1 _ _ old
      cases target : f.target <;> rw [target] at prior <;> first | trivial | exact prior | exact sockets prior
  · intro id f hit o
    rcases rows hit with rfl | old
    · intro eq; cases eq
    · exact h.2.2.2.files id f old o

/-- The installed description, the allocation counter and every pre-existing
wait satisfy the stop predicate immediately after a fresh socket is allocated. -/
theorem socket_install_stop {h s table fd status flag} (stop : KernelStop h s)
    (only : OnlyVsockSockets s.external) (clean : VM.NoKvm s.external) (sock : LinuxUser.Socket)
    (freshState : sock.protocolState = .vsock .unconnected) :
    KernelStop h (withReturnFiles s (socketInstall s.external sock table fd status flag)) ∧
      VM.NoKvm (socketInstall s.external sock table fd status flag) := by
  have frames := allocated (k := s.external) ⟨stop.files,stop.ownership.1,stop.ownership.2,clean⟩
    sock table fd status flag
  exact ⟨stop_of_socket_install stop only sock table fd status flag freshState frames.1 ⟨frames.2.1,frames.2.2.1⟩,
    frames.2.2.2⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
