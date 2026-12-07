import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Contracts.Wire.Vsock

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The socket-wait validity check identifies the endpoint, the remaining length,
and the blocking mode for both VSOCK transfer directions. -/
theorem transfer_socket_source {h s tid t entry it} (field : KernelStop h s) (sending : Bool)
    (found : s.external.task? tid = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (if sending then .send it else .receive it)))) :
    (0 < it.remaining ∧ it.flags &&& Socket.Message.MSG_DONTWAIT = 0) ∧
    ∃ opened id sock peer q, s.external.openFiles.openFiles.get? it.file = some opened ∧
      opened.target = .socket id ∧ s.external.socket? id = some sock ∧ sock.protocolState = .vsock (.connected peer q) ∧
      s.external.sockets.waitSocket? s.external.openFiles it.file = some sock := by
  have valid := List.all_eq_true.mp field.sockets.1 (tid,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have v : (0 < it.remaining ∧ it.flags &&& Socket.Message.MSG_DONTWAIT = 0) ∧
      (s.external.sockets.waitSocket? s.external.openFiles it.file).any
        (fun sock => sock.vsockState?.any (fun state => state matches .connected ..)) = true := by
    cases sending <;>
      simp only [Task.heldWait,blocked,SocketTable.socketWaitValid,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,
        beq_iff_eq] at valid <;> exact ⟨⟨valid.1.1.2,valid.1.2⟩,valid.2⟩
  obtain ⟨sock,lookup,check⟩ := (Option.any_eq_true _ _).mp v.2
  obtain ⟨st,vsock,ok⟩ := (Option.any_eq_true _ _).mp check
  cases st <;> try contradiction
  rename_i peer q
  have proto : sock.protocolState = .vsock (.connected peer q) := by
    unfold LinuxUser.Socket.vsockState? at vsock
    split at vsock <;> cases vsock <;> assumption
  have waited := lookup
  unfold SocketTable.waitSocket? at lookup
  obtain ⟨opened,file,lookup⟩ := Option.bind_eq_some_iff.mp lookup
  obtain ⟨_,_,which⟩ := Option.bind_eq_some_iff.mp lookup
  cases target : opened.target <;> rw [target] at which <;> try contradiction
  rename_i id
  exact ⟨v.1,opened,id,sock,peer,q,file,target,which,proto,waited⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
