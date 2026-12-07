import ProvableZdr.Gate.Contracts.Wire.WriteResumeLive

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls

/-- Classify the accepted credit retry for its original frame and archived syscall. -/
theorem resumed_write_call_outcome {h s w answers u es c pre issued old ch f next b j}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (nr : c.nr = 1)
    (archived : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (retained : WriteWaitDescriptorRetained) : WriteOutcome h pre issued ⟨s,.resume pid1 answers,u,es⟩ c ch f := by
  obtain ⟨task,entry,it,found,blocked,_⟩ := p.iterator
  obtain ⟨sock,peer,q,conn,_,_⟩ := resume_session_socket p rfl found blocked [] (some []) (Engine.cpuInfo P)
  by_cases stopped : (sock.shutdown.write || q.peerReadShut) = true
  · exact (resumed_write_fault_outcome inv mi p step call nr archived retained conn.socket conn.connection stopped).2
  have openWrite : sock.shutdown.write = false := by cases shut : sock.shutdown.write <;> simp_all
  have openPeer : q.peerReadShut = false := by cases shut : q.peerReadShut <;> simp_all
  exact resumed_live_write_outcome inv mi p step call nr archived retained conn.socket conn.connection
    openWrite openPeer

/-- Every accepted resume of a pending frame write has the site's wire post.
The syscall entry and descriptor witnesses refer to the same blocked call. -/
theorem resumed_write_post {h s w answers u es c pre issued old ch f next b j site}
    (inv : Invariant installed h s w) (mi : MachineInv s) (owner : siteAt h s = site)
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (archived : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (retained : WriteWaitDescriptorRetained) : WirePost site h s w (.resume pid1 answers) := by
  exact Contracts.Reply.post_of_write_outcome inv owner p step call pid nr
    (resumed_write_call_outcome inv mi p step call nr archived retained)

end ProvableZdr.Gate.Contracts.Wire
