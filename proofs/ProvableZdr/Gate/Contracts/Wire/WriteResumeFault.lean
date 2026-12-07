import ProvableZdr.Gate.Contracts.Wire.WriteResumeHistory

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs
open LinuxUser.Syscalls.Socket.Message

/-- A resumed write on a closed channel consumes no answers. Prior progress
takes precedence over the errno. -/
theorem resumed_send_fault {k : KernelData} {task entry it id sock peer q answers cpu}
    (found : k.task? pid1 = some task) (facts : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (actions : Proof.Files.defaultActions k)
    (conn : Connected ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ it id sock peer q)
    (stopped : (sock.shutdown.write || q.peerReadShut) = true) :
    ∃ err : Errno, (Socket.Vsock.send it).run ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
      .ok (.returns (if it.completed == 0 then err.result else BitVec.ofNat 64 it.completed),
        ⟨resumeKernel k task entry,answers,[],some [],cpu⟩) := by
  exact ⟨Errno.EPIPE,resumed_send_shutdown found facts quiet actions conn stopped⟩

/-- Each error return of the resumed writer is below the frame length,
whether it reports an errno or the already sent prefix count. -/
theorem stopped_write_short {rx f offset} (permitted : publicOrSealed rx f) (before : offset < f.encode.size) (err : Errno) :
    (if offset == 0 then err.result else BitVec.ofNat 64 offset).toInt < Int.ofNat f.encode.size := by
  split
  · change (BitVec.ofInt 64 (-(err.val : Int))).toInt < _
    obtain ⟨lo,hi⟩ := err.property
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    exact Int.lt_of_lt_of_le (by omega) (Int.natCast_nonneg _)
  · have body := public_frame_bound permitted
    have encoding := wire_size f
    have count : (BitVec.ofNat 64 offset).toNat = offset := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [count]; omega),count]
    exact Int.ofNat_lt.mpr before

/-- A resumed fault consumes no answers and returns an error or the earlier prefix count. -/
theorem resumed_write_fault_outcome {h s w answers u es c pre issued old ch f next b j sock peer q}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (nr : c.nr = 1)
    (archived : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (retained : WriteWaitDescriptorRetained) (socket : s.external.socket? ch.socket = some sock)
    (protocol : sock.protocolState = .vsock (.connected peer q))
    (stopped : (sock.shutdown.write || q.peerReadShut) = true) :
    answers = [] ∧ WriteOutcome h pre issued ⟨s,.resume pid1 answers,u,es⟩ c ch f := by
  obtain ⟨task,entry,it,found,blocked,_,offset,_,_⟩ := p.iterator
  obtain ⟨sock',peer',q',conn,_,_⟩ := resume_session_socket p rfl found blocked answers (some []) (Engine.cpuInfo P)
  have route : s.external.socket? ch.socket = some sock' := conn.socket
  cases Option.some.inj (route.symm.trans socket)
  cases conn.connection.symm.trans protocol
  obtain ⟨_,t,en,wait,lookup,phase,number,_,_⟩ := Attempt.call_resume rfl call
  cases Option.some.inj (lookup.symm.trans found)
  cases phase.symm.trans blocked
  have stream : Connected ⟨resumeKernel s.external task entry,answers,[],some [],Engine.cpuInfo P⟩ it ch.socket sock peer q :=
    ⟨conn.file,conn.socket,conn.connection⟩
  obtain ⟨err,result⟩ := resumed_send_fault found inv.endpoint.pid1Process inv.endpoint.pid1Quiet mi.defaultActions stream stopped
  obtain ⟨empty,history⟩ := resumed_write_return_history inv mi p step archived found blocked (number.symm.trans nr)
    retained (sockets := s.external.sockets) result
  have short := stopped_write_short p.prepared.authorized.public (offset ▸ p.bounds) err
  exact ⟨empty,.error history short⟩

end ProvableZdr.Gate.Contracts.Wire
