import ProvableZdr.Gate.Contracts.Wire.WriteClosedPost

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls

/-- Classify the initial reply for the particular reservation recovered at this call. -/
theorem first_write_reply_outcome {h s w answers u es c pre issued old ch f next b j}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1) :
    WriteOutcome h pre issued ⟨s,.reply answers,u,es⟩ c ch f := by
  obtain ⟨caller,_⟩ := initial_write_call call pid nr
  obtain ⟨_,_,_,sock,peer,q,_,_,_,_,_,_,found,connected,_⟩ := initial_session_socket p.fd pid caller.selected
  by_cases closed : (sock.shutdown.write || q.peerReadShut) = true
  · exact first_closed_write_outcome inv mi p path step call pid nr found connected closed
  have openWrite : sock.shutdown.write = false := by cases eq : sock.shutdown.write <;> simp_all
  have openPeer : q.peerReadShut = false := by cases eq : q.peerReadShut <;> simp_all
  exact first_live_write_outcome inv mi p path step call pid nr found connected openWrite openPeer

/-- The first reply to any measured session write has its site's wire post.
The pending reservation identifies the frame and the history identifies its
wrapper call. The engine step determines every descriptor and transport case. -/
theorem first_write_reply_post {h s w answers u es c pre issued old ch f next b j site}
    (inv : Invariant installed h s w) (mi : MachineInv s) (owner : siteAt h s = site)
    (p : PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1) :
    WirePost site h s w (.reply answers) := by
  exact Contracts.Reply.post_of_write_outcome inv owner p step call pid nr
    (first_write_reply_outcome inv mi p path step call pid nr)

end ProvableZdr.Gate.Contracts.Wire
