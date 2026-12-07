import ProvableZdr.Gate.Contracts.Wire.Pending
import ProvableZdr.Gate.Proof.BootModel

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

theorem read_permitted {m e c} (parent : c.tid = pid1) (read : c.nr = 0) :
    permittedCall m e c := by simp [permittedCall, parent, read]

/-- Apply the gate's frozen syscall policy to the open description retained
by the kernel, including after the write blocks. -/
theorem write_permitted {h e c w pre issued old ch f next b j}
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    (parent : c.tid = pid1) (write : c.nr = 1) : permittedCall installed e c := by
  obtain ⟨_,_,file,atFd,id,_⟩ := p.fd
  have target : file.target = .socket ch.socket := by
    cases ht : file.target <;> simp [installed, vsockAPI, ht] at id <;> simp_all
  simp [permittedCall, parent, write, atFd, target]

/-- A session-socket stream event appends its exact bytes. All the other
channel fields, including the heartbeat, retain their old values. -/
theorem session_packet {h : List Edge} {e : Edge} {id bs}
    (actor : e.actor = some pid1)
    (events : e.events = [.socketOutput id (.stream bs)])
    (route : (channels (vsockOut installed.vsock (history h))).active.lookup id = some 5000) :
    let old := channels (vsockOut installed.vsock (history h))
    channels (vsockOut installed.vsock (history (h ++ [e]))) =
      {old with session := old.session ++ octets bs} := by
  intro old
  have ops : vsockOut installed.vsock (history (h ++ [e])) =
      vsockOut installed.vsock (history h) ++ [(some pid1, .stream id (octets bs))] := by
    simp [vsockOut, events, installed, vsockAPI, actor]
  rw [ops]
  unfold channels
  rw [List.foldl_append]
  change (match old.active.lookup id with
    | some 9000 => {old with heartbeat := old.heartbeat ++ octets bs}
    | some 5000 => {old with session := old.session ++ octets bs}
    | _ => {old with valid := false}) = _
  change old.active.lookup id = some 5000 at route
  rw [route]
  rfl

end ProvableZdr.Gate.Contracts.Wire
