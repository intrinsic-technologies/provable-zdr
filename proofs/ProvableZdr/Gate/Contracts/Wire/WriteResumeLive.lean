import ProvableZdr.Gate.Contracts.Wire.WriteResumeCredit

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUser.Syscalls.Socket.Message

/-- Classify every accepted resume on an open session stream. The input
packet determines allocation and copy errors. A successful packet carries
the exact suffix from the saved buffer, even on a nonblocking short write. -/
theorem resumed_live_write_outcome {h s w answers u es c pre issued old ch f next b j sock peer q}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (nr : c.nr = 1)
    (archived : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (retained : WriteWaitDescriptorRetained) (socket : s.external.socket? ch.socket = some sock)
    (protocol : sock.protocolState = .vsock (.connected peer q))
    (openWrite : sock.shutdown.write = false) (openPeer : q.peerReadShut = false) :
    WriteOutcome h pre issued ⟨s,.resume pid1 answers,u,es⟩ c ch f := by
  obtain ⟨task,entry,it,found,blocked,_,offset,length,bufs⟩ := p.iterator
  obtain ⟨sock',peer',q',route,_,remotePort⟩ := resume_session_socket p rfl found blocked [] (some []) (Engine.cpuInfo P)
  have lookup : s.external.socket? ch.socket = some sock' := route.socket
  cases Option.some.inj (lookup.symm.trans socket)
  cases route.connection.symm.trans protocol
  have port : peer.port ≠ 4294967295#32 := by intro eq; rw [eq] at remotePort; contradiction
  have number : (Engine.syscallNumber entry.context).toNat = 1 := by
    simp [Edge.call,found,blocked] at call
    exact (congrArg Call.nr call).trans nr
  let k := resumeKernel s.external task entry
  let cpu := Engine.cpuInfo P
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  have conn : Connected ctx it ch.socket sock peer q := ⟨route.file,route.socket,route.connection⟩
  have before : it.completed < f.encode.size := offset ▸ p.bounds
  have remaining : it.remaining ≠ 0 := by omega
  have small := public_frame_bound p.prepared.authorized.public
  have size := wire_size f
  have room : it.remaining ≤ LinuxUser.Socket.vsockMaxPacket := by change it.remaining ≤ 65536; omega
  have stopped {err : Errno} {rest}
      (body : (Socket.Vsock.send it).run ctx = .ok (.returns
        (if it.completed == 0 then err.result else BitVec.ofNat 64 it.completed),⟨k,rest,[],some [],cpu⟩)) :
      WriteOutcome h pre issued ⟨s,.resume pid1 answers,u,es⟩ c ch f := by
    have history := (resumed_write_return_history inv mi p step archived found blocked number retained
      (sockets := k.sockets) body).2
    exact .error history (stopped_write_short p.prepared.authorized.public before err)
  by_cases zero : q.sendSpace = 0
  · have wait := send_no_credit_on_stream conn openWrite openPeer port remaining zero
    apply resumed_credit_outcome (rest := answers) (bytes := []) inv mi p step call nr archived retained
        found blocked conn (by omega) (by simp [zero,octets]; rfl)
    simpa only [zero,ite_true] using wait
  let n := min it.remaining q.sendSpace
  have positive : 0 < n := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero remaining,Nat.pos_of_ne_zero zero⟩
  have limit : it.completed+n ≤ f.encode.size := by dsimp only [n]; omega
  obtain ⟨sp,vm,mapped⟩ := frame_buffer inv p
  have space := inv.endpoint.refined.machine.images.taskSpace task found ▸ vm
  have active : k.currentSpace? = some sp := by
    simpa [k,resumeKernel,KernelData.currentSpace?,KernelData.currentTask?,task?_setTask,KernelData.space?,KernelData.setTask,KernelData.task?] using
      (show s.external.space? task.space = some sp from space)
  have range : AddressSpace.isUserRange (0x5510e1+it.completed) n = true := by
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]
    change 5574881 + it.completed ≤ 140737488351232 ∧ n ≤ 140737488351232 - (5574881+it.completed)
    omega
  have layout : it.buffers = [⟨0x5510e1+it.completed,f.encode.size-it.completed⟩] := by
    rw [bufs]; simp only [Files.advanceBuffers,ite_eq_left before]
  have refuse {err : ReplyError} (kind : err = .missing ∨ err = .invalid)
      (stop : (Socket.Vsock.send it).run ctx = .error (.input err)) : False := by
    obtain ⟨r,run,_⟩ := Attempt.resume_step_run step
    obtain ⟨_,procs⟩ := mi.procs
    have off := (Contracts.Reply.blocked_write_position mi.pid1Ctx procs.tasks found blocked number).1
    have quiet := inv.endpoint.pid1Quiet.not_pending found
    have normal := write_resume_ordinary found blocked off quiet run
    have rejected := write_resume_transfer_refused found blocked off normal kind
      ((quiet_resume_send s.external task entry it answers cpu quiet).trans stop)
    rw [rejected] at run
    contradiction
  rcases error_answer_cases ctx [.ENOMEM] with ⟨rest,granted,alloc⟩ | ⟨err,rest,_,_,alloc⟩ | ⟨err,kind,bad⟩
  · obtain copied | fault | invalid := mapped_gather_cases rest cpu active positive (by omega : n ≤ f.encode.size-it.completed)
        range (mapped it.completed n limit)
    · obtain ⟨bytes,tail,input,copy⟩ := copied
      rw [← layout] at copy
      have raw := send_packet_on_stream conn openWrite openPeer
        (by simpa using port) room positive alloc copy
      obtain ⟨original,read,slice⟩ := gather_frame_slice p found space (kernel := k) rfl active positive limit
        (mapped it.completed n limit) tail (some []) cpu
      rw [← bufs] at read
      subst rest
      rw [copy] at read
      cases read
      by_cases short : q.sendSpace < it.remaining
      · have allCredit : n = q.sendSpace := Nat.min_eq_right (Nat.le_of_lt short)
        apply resumed_credit_outcome (rest := tail) inv mi p step call nr archived retained found blocked conn short (allCredit ▸ slice)
        simp only [ite_eq_right zero]
        have left' : (advance it q.sendSpace).remaining ≠ 0 := by
          change it.remaining-q.sendSpace ≠ 0
          omega
        simpa only [show min it.remaining q.sendSpace = q.sendSpace from allCredit,ite_eq_right left',sentKernel,ctx,k,cpu,List.nil_append] using raw
      · have allBytes : n = it.remaining := Nat.min_eq_left (Nat.le_of_not_gt short)
        have done : (advance it (min it.remaining q.sendSpace)).remaining = 0 := by
          change it.remaining-n = 0
          omega
        have total : (advance it (min it.remaining q.sendSpace)).completed = f.encode.size := by
          change it.completed+n = f.encode.size
          omega
        simp only [done,ite_true,total] at raw
        have history := (resumed_write_return_history inv mi p step archived found blocked number retained
          (sockets := (sentKernel k ch.socket peer q n).sockets) raw).2
        apply WriteOutcome.returned history (public_write_count p.prepared.authorized.public) p.bounds (Nat.le_refl _)
        rw [← offset]; simpa only [allBytes,length] using slice
    · obtain ⟨tail,_,failed⟩ := fault
      rw [← layout] at failed
      exact stopped (err := .ENOMEM) (send_copy_error_on_stream conn openWrite openPeer
        port room positive alloc failed)
    · obtain ⟨err,kind,failed⟩ := invalid
      rw [← layout] at failed
      exact (refuse kind (send_packet_input_stop_on_stream conn openWrite openPeer port room
        positive (.inr ⟨_,alloc,failed⟩))).elim
  · exact stopped (err := err) (send_allocation_error_on_stream conn openWrite openPeer
      port room positive alloc)
  · exact (refuse kind (send_packet_input_stop_on_stream conn openWrite openPeer port room
      positive (.inl bad))).elim

end ProvableZdr.Gate.Contracts.Wire
