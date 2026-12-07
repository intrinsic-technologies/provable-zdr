import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteReply
import ProvableZdr.Gate.Contracts.Wire.WriteResumeFault
import ProvableZdr.Gate.Contracts.Wire.ResumeBlock

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message
open ProvableZdr.Gate.Contracts.Wire

/-- A one-byte send cannot both emit a packet and remain blocked. A successful retry parks
the task with result one. A retry without credit can leave the original wait intact. -/
inductive WriteRetried (k : KernelData) (task : Task) (entry : SyscallEntry)
    (id : SocketId) (r : Syscalls.Result) : Prop where
  | quiet (v : BitVec 64) (ne : v ≠ 1)
      (kernel : r.kernel = parkedWriter k task entry v k.sockets) (events : r.events = [])
  | blocked (kernel : r.kernel = k.setTask pid1 task) (events : r.events = [])
  | sent (sockets : LinuxUser.SocketTable) (same : SamePeers k.sockets sockets)
      (sock : LinuxUser.Socket) (peer : LinuxUser.Socket.VsockAddress) (q : LinuxUser.Socket.VsockStream)
      (found : k.socket? id = some sock) (protocol : sock.protocolState = .vsock (.connected peer q))
      (kernel : r.kernel = parkedWriter k task entry 1 sockets)
      (events : r.events = [.socketOutput id (.stream [0xb7])])

theorem heartbeat_write_retry {h s task entry it answers r file id sock}
    (mi : MachineInv s) (layout : Control.ImageLayout h s)
    (row : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry (.socket (.vsock (.send it))))
    (off : s.external.current ≠ some pid1) (opened : s.external.openFiles.openFiles.get? it.file = some file)
    (target : file.target = .socket id) (found : s.external.socket? id = some sock)
    (retained : DescriptorRetains s.external it.file)
    (buf : it.buffers = [⟨0x40714e,1⟩]) (len : it.remaining = 1) (start : it.completed = 0)
    (port : ∀ peer q, sock.protocolState = .vsock (.connected peer q) → peer.port = 9000)
    (run : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r) :
    WriteRetried s.external task entry id r := by
  let k := resumeKernel s.external task entry
  let cpu := Engine.cpuInfo P
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  have quiet := mi.pid1.pid1Quiet.not_pending row
  have normal := write_resume_ordinary row phase off quiet run
  have handler := quiet_resume_send s.external task entry it answers cpu quiet
  have returned {v rest S events} (body : (Socket.Vsock.send it).run ctx =
      .ok (.returns v,⟨{k with sockets := S},rest,events,some [],cpu⟩)) :
      r = ⟨.returns 0,parkedWriter s.external task entry v S,events⟩ := by
    have transfer := handler.trans body
    have finish := write_resume_no_restart row phase off quiet transfer run
    have ordinary : (v == Errno.ERESTART_RESTARTBLOCK.result) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      exact (by decide : Errno.restartCode? Errno.ERESTART_RESTARTBLOCK.result ≠ none) (eq ▸ finish)
    exact (resume_write_return_result mi.pid1.noKvm row phase off normal finish ordinary retained transfer run).2
  have stopped {err : Errno} {rest} (body : (Socket.Vsock.send it).run ctx =
      .ok (.returns err.result,⟨k,rest,[],some [],cpu⟩)) : WriteRetried s.external task entry id r := by
    rw [returned (S := k.sockets) body]
    exact .quiet _ (errno_ne_one _) rfl rfl
  have refuse {err : ReplyError} (kind : err = .missing ∨ err = .invalid)
      (bad : (Socket.Vsock.send it).run ctx = .error (.input err)) : False := by
    have rejected := write_resume_transfer_refused row phase off normal kind (handler.trans bad)
    rw [rejected] at run
    contradiction
  obtain ⟨st, protocol⟩ := mi.sockets id sock found
  have held : (vsockHeld it.file).run ctx = .ok ((id,sock,st),ctx) :=
    vsockHeld_run (f := file) opened target found protocol
  cases st with
  | connected peer q =>
    have conn : Connected ctx it id sock peer q := ⟨⟨file,opened,target⟩,found,protocol⟩
    by_cases fault : (sock.shutdown.write || q.peerReadShut) = true
    · obtain ⟨err, body⟩ := resumed_send_fault row mi.pid1.pid1Process mi.pid1.pid1Quiet mi.defaultActions conn fault
      exact stopped (err := err) (by simpa only [start, beq_self_eq_true, ite_true] using body)
    have openWrite : sock.shutdown.write = false := by cases h : sock.shutdown.write <;> simp_all
    have openPeer : q.peerReadShut = false := by cases h : q.peerReadShut <;> simp_all
    have portNe : peer.port ≠ 4294967295#32 := by rw [port peer q protocol]; decide
    by_cases zero : q.sendSpace = 0
    · have wait := send_no_credit_on_stream conn openWrite openPeer portNe (by rw [len]; decide) zero
      by_cases blocking : it.flags &&& MSG_DONTWAIT = 0
      · let active := {task with phase := Task.Phase.syscall entry}
        have selected : k.currentTask? = some active := by
          change (resumeKernel s.external task entry).task? pid1 = _
          simp [resumeKernel,task?_setTask,active]
        have park := block_on_credit (ctx := ctx) it rfl selected rfl (show active.signalPending = false from quiet) blocking
        have body := handler.trans (wait.trans park)
        let last := k.setTask pid1 {active with phase := .blocked entry (.socket (.vsock (.send it)))}
        have after : last.task? pid1 = some {active with phase := .blocked entry (.socket (.vsock (.send it)))} := by
          simp [last,task?_setTask]
        have result := resumed_send_block_result row phase off quiet (bne_iff_ne.mpr normal) body rfl after rfl rfl
        have restore : {last with current := s.external.current} = s.external.setTask pid1 task := by
          have taskEq : {active with phase := .blocked entry (.socket (.vsock (.send it)))} = task := by
            simp [active,← phase]
          dsimp only [last,k,resumeKernel]
          rw [taskEq]
          change (s.external.setTask pid1 _).setTask pid1 task = _
          exact setTask_setTask_of_present row _ _
        cases answers with
        | nil =>
          rw [result] at run
          cases run
          exact .blocked restore rfl
        | cons a rest => rw [result] at run; cases run
      · have stop : (waitForCredit it).run ctx =
            .ok (.returns Errno.EAGAIN.result,ctx) := by
          simp only [waitForCredit,bne_iff_ne.mpr blocking,ite_true,start,beq_self_eq_true]
          rfl
        exact stopped (err := .EAGAIN) (wait.trans stop)
    have one : min it.remaining q.sendSpace = 1 := by rw [len]; omega
    have positive : 0 < min it.remaining q.sendSpace := by rw [one]; decide
    have room : it.remaining ≤ LinuxUser.Socket.vsockMaxPacket := by rw [len]; decide
    obtain ⟨_,_,_,sp,_,sp0,_⟩ := layout.source
    have space : k.currentSpace? = some sp := by
      unfold KernelData.currentSpace? KernelData.currentTask?
      simp [k,resumeKernel,KernelData.setTask,KernelData.task?,KernelData.space?,layout.taskSpace _ row]
      exact sp0
    have full : sp.accessiblePrefix k.backing .read 0x40714e 1 = 1 := (heartbeat_buffer layout sp0).1
    rcases error_answer_cases ctx [.ENOMEM] with
      ⟨after,ans,alloc⟩ | ⟨err,after,mem,ans,alloc⟩ | ⟨err,kind,invalid⟩
    · obtain copied | fault | invalid := mapped_gather_cases (k := k) (length := 1) after cpu space
        (by decide : 0 < 1) (Nat.le_refl 1) (by decide) full
      · obtain ⟨bytes, rest, ans', _⟩ := copied
        subst ans'
        have copy : (gather it.buffers (min it.remaining q.sendSpace)).run {ctx with answers := .ok :: rest} =
            .ok (some [0xb7], ⟨k,rest,[],some [],cpu⟩) := by
          rw [buf,one]; exact heartbeat_gather (k := k) layout sp0 rfl space rest (some []) cpu
        have sent := send_packet_on_stream conn openWrite openPeer
          (by simpa using portNe) room positive alloc copy
        have done_ : (advance it (min it.remaining q.sendSpace)).remaining = 0 := by simp only [advance,len]; omega
        have count : (advance it (min it.remaining q.sendSpace)).completed = 1 := by simp [advance,start,one]
        dsimp only at sent
        rw [ite_eq_left done_,count] at sent
        rw [returned sent]
        refine .sent _ (SamePeers.modify ?_) sock peer q found protocol rfl rfl
        intro s' eq
        cases Option.some.inj (eq.symm.trans found)
        simp [peerOf,LinuxUser.Socket.vsockState?,protocol]
      · obtain ⟨rest, -, failed⟩ := fault
        have noCopy : (gather it.buffers (min it.remaining q.sendSpace)).run {ctx with answers := after} =
            .ok (none, ⟨k,rest,[],some [],cpu⟩) := by rw [buf,one]; exact failed
        have body := send_copy_error_on_stream conn openWrite openPeer
          portNe room positive alloc noCopy
        apply stopped (err := .ENOMEM)
        simpa only [start,beq_self_eq_true,ite_true] using body
      · obtain ⟨err,kind,failed⟩ := invalid
        rw [← buf,← one] at failed
        exact (refuse kind (send_packet_input_stop_on_stream conn openWrite
          openPeer portNe room positive (.inr ⟨_,alloc,failed⟩))).elim
    · have body := send_allocation_error_on_stream conn openWrite openPeer
        portNe room positive alloc
      apply stopped (err := err)
      simpa only [start,beq_self_eq_true,ite_true] using body
    · exact (refuse kind (send_packet_input_stop_on_stream conn openWrite
        openPeer portNe room positive (.inl invalid))).elim
  | _ =>
    apply stopped (err := .ENOTCONN)
    unfold Socket.Vsock.send
    change (vsockHeld it.file >>= _).run ctx = _
    rw [StateT.run_bind,held,ok_bind]
    rfl

end ProvableZdr.Gate.Proof.Boot.K2d
