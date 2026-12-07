import ProvableZdr.Gate.Contracts.Wire.WriteAccess
import ProvableZdr.Gate.Contracts.Reply.Classified

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- The first scalar write's allocation and copy answers on a connected
stream. The pinned VSOCK write has no policy answer. -/
def FirstWritePacket (answers : List Answer) (sock : LinuxUser.Socket) (q : LinuxUser.Socket.VsockStream) : Prop :=
  sock.shutdown.write = false ∧ q.peerReadShut = false ∧
    (answers = (if q.sendSpace = 0 then [] else readyAnswers) ∨
      ∃ fault : ReadyFailure, 0 < q.sendSpace ∧ answers = fault.answers)

/-- Lift the accepted first packet to the measured write outcome. The source
fixes the connected peer and payload. The file mode decides whether a short
write returns its count immediately or blocks on the remaining bytes. -/
theorem first_write_packet {h s w answers u es c pre issued old ch f next b j}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (packet : ∀ file sock peer q, (Edge.mk s (.reply answers) u es).callFile c = some file →
      file.writable?.isSome = true → s.external.socket? ch.socket = some sock →
      sock.protocolState = .vsock (.connected peer q) → FirstWritePacket answers sock q) :
    WriteOutcome h pre issued ⟨s,.reply answers,u,es⟩ c ch f := by
  obtain ⟨caller,pending,number,args⟩ := initial_write_call call pid nr
  obtain ⟨table,desc,file,sock,peer,q,tab,lookup,ofd,opened,seen,target,found,connected,_,port⟩ :=
    initial_session_socket p.fd pid caller.selected
  by_cases writable : file.writable?.isSome = true
  · have descriptor : WritableSocket s.external c.args ch.socket := ⟨table,desc,file,tab,lookup,opened,target,writable⟩
    have present : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
    obtain ⟨_,procs⟩ := mi.procs
    have refresh := mi.childCalls.refresh procs.tasks present
    have unregistered := mi.childCalls.rseq pid1 caller.task present
    obtain ⟨openWrite,openPeer,answer⟩ := packet file sock peer q seen writable found connected
    · have routed : (peer.port == -1) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro bad
        rw [bad] at port
        contradiction
      rcases answer with success | ⟨fault,credit,failed⟩
      · cases mode : file.hasFlag Syscalls.Files.OpenFlags.O_NONBLOCK with
        | false =>
          exact first_write_outcome_on_open inv p path pending number args
            ⟨table,desc,file,tab,lookup,opened,ofd,target,writable,mode⟩ found connected
            openWrite openPeer routed refresh unregistered success step
        | true =>
          by_cases short : q.sendSpace < f.encode.size
          · exact Contracts.Reply.nonblocking_classified_on_open inv p path pending number args tab lookup opened target
              writable mode found connected openWrite openPeer routed short refresh success
          · have full := Nat.le_of_not_gt short
            have encoding := wire_size f
            have enough : 0 < q.sendSpace := by omega
            have normal : answers = readyAnswers := by simpa [Nat.ne_of_gt enough] using success
            obtain ⟨rfl⟩ := normal
            have run := frame_full_execution_on_open inv p number args descriptor found connected openWrite
              openPeer routed full
            have initial : (monAt installed h).sentBytes = 0 := p.iterator
            exact .returned (.reply rfl path pending run rfl refresh)
              (public_write_count p.prepared.authorized.public) (initial ▸ (by omega)) (Nat.le_refl _)
              (by simp [initial,octets,bytes_list])
      · exact first_write_failure_on_open fault inv p path number args descriptor found connected openWrite
          openPeer routed credit pending refresh (congrArg Decision.reply failed)
  · apply first_write_unwritable inv mi p path step call pid nr
    intro other actual
    cases Option.some.inj (actual.symm.trans seen)
    exact Option.not_isSome_iff_eq_none.mp writable

end ProvableZdr.Gate.Contracts.Wire
