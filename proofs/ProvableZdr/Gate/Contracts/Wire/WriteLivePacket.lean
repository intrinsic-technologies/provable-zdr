import ProvableZdr.Gate.Contracts.Wire.WriteCopyPacket

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs
open LinuxUser.Syscalls.Socket.Message

private theorem sent_packet_exhausted {k final : KernelData} {raw : RawArguments} {answers rest cpu events r task entry}
    (it : SocketTransfer)
    (body : (Write.execute (Write.Arguments.decode raw)).run ⟨k,answers,[],some [],cpu⟩ =
      if it.remaining = 0 then .ok (.returns (BitVec.ofNat 64 it.completed),⟨final,rest,events,some [],cpu⟩)
      else (waitForCredit it).run ⟨final,rest,events,some [],cpu⟩)
    (noKvm : VM.NoKvm final) (current : final.current = some pid1) (selected : final.currentTask? = some task)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (run : Syscalls.execute k 1 raw answers cpu = .ok r) : rest = [] := by
  have released := And.intro noKvm.allKvmReferenced (show final.currentTask?.isSome = true by simp [selected])
  split at body
  · exact write_packet_exhausted body (fun _ _ => released) run
  · let ctx : Context := ⟨final,rest,events,some [],cpu⟩
    by_cases blocking : it.flags &&& MSG_DONTWAIT = 0
    · have park := block_on_credit (ctx := ctx) it current selected phase quiet blocking
      exact write_packet_exhausted (body.trans park) (by intro v eq; cases eq) run
    · have returned : (waitForCredit it).run ctx = .ok (.returns
          (if it.completed == 0 then Errno.EAGAIN.result else BitVec.ofNat 64 it.completed),ctx) := by
        simp only [waitForCredit,bne_iff_ne.mpr blocking,ite_true]
        rfl
      exact write_packet_exhausted (body.trans returned) (fun _ _ => released) run

/-- An accepted initial write on a live connected gate socket has one of
the measured complete, short, blocked or error packets, for any input list. -/
theorem live_write_packet {h e c w pre issued old ch f next b j}
    (inv : Invariant installed h e.before w) (p : PendingSend installed h e c w pre issued old ch f next b j)
    (caller : KernelData.PendingSyscall e.before.external pid1)
    {answers cpu r table desc file sock peer q} (tab : e.before.external.currentFileTable? = some table)
    (lookup : table.descriptors.get? (c.args.arg1.setWidth 32).toNat = some desc)
    (opened : e.before.external.openFiles.openFiles.get? desc.openFileId = some file) (target : file.target = .socket ch.socket)
    (writable : file.writable?.isSome = true) (found : e.before.external.socket? ch.socket = some sock)
    (protocol : sock.protocolState = .vsock (.connected peer q))
    (openWrite : sock.shutdown.write = false) (openPeer : q.peerReadShut = false)
    (port : peer.port ≠ 4294967295#32)
    (run : Syscalls.execute e.before.external 1 c.args answers cpu = .ok r) : FirstWritePacket answers sock q := by
  let k := e.before.external
  let it := writeIterator c.args desc file
  let n := min it.remaining q.sendSpace
  obtain ⟨len,bufs,range⟩ := frame_iterator p desc file
  change it.remaining = f.encode.size at len
  have bodyBound := public_frame_bound p.prepared.authorized.public
  have encoding := wire_size f
  have within : n ≤ f.encode.size := len ▸ Nat.min_le_left _ _
  have room : it.remaining ≤ LinuxUser.Socket.vsockMaxPacket := by change it.remaining ≤ 65536; omega
  have task : k.task? pid1 = some caller.task := Option.get_mem caller.present
  have current : k.current = some pid1 := caller.selected
  have selected : k.currentTask? = some caller.task := by simp [KernelData.currentTask?,current,task]
  have phase := Cleanup.phase_of_pending caller
  have quiet := inv.endpoint.pid1Quiet.not_pending task
  have present : k.currentTask?.isSome = true := by simp [selected]
  have released := And.intro inv.endpoint.noKvm.allKvmReferenced present
  obtain ⟨sp,vm,window⟩ := frame_buffer inv p
  have active : k.currentSpace? = some sp := by
    have space : k.space? caller.task.space = some sp := inv.endpoint.refined.machine.images.taskSpace caller.task task ▸ vm
    simp [KernelData.currentSpace?,selected,space]
  by_cases zero : q.sendSpace = 0
  · exact zero_credit_packet tab lookup opened target writable found protocol active range caller.selected selected phase
      quiet inv.endpoint.noKvm openWrite openPeer port (by change it.remaining ≠ 0; omega) zero run
  have credit := Nat.pos_of_ne_zero zero
  have positive : 0 < n := Nat.lt_min.mpr ⟨by omega,credit⟩
  refine ⟨openWrite,openPeer,?_⟩
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  have conn : Connected ctx it ch.socket sock peer q := ⟨⟨file,opened,target⟩,found,protocol⟩
  have raw := scalar_vsock_run (answers := answers) (cpu := cpu) tab lookup opened target writable found protocol active range
  have refuse {err : ReplyError} (kind : err = .missing ∨ err = .invalid)
      (bad : (Socket.Vsock.send it).run ctx = .error (.input err)) : False := by
    have stop := write_input_refused kind (raw.trans bad)
    rw [stop] at run
    contradiction
  rcases error_answer_cases ctx [.ENOMEM] with ⟨after,granted,alloc⟩ | ⟨err,after,member,input,alloc⟩ | ⟨err,kind,invalid⟩
  · obtain copied | fault | invalid := frame_gather_cases after cpu active positive within (by omega : f.encode.size ≤ 13889)
      (window 0 n (by omega))
    · obtain ⟨bytes,tail,copyInput,copy⟩ := copied
      rw [← bufs] at copy
      have emitted := send_packet_on_stream conn openWrite openPeer (by simpa using port) room positive alloc copy
      let next := advance it n
      have clean : VM.NoKvm (sentKernel k ch.socket peer q n) := ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
      have empty : tail = [] := sent_packet_exhausted next (raw.trans emitted) clean caller.selected selected phase quiet run
      exact .inl (by change answers = _ at granted; simp [granted,copyInput,empty,zero])
    · obtain ⟨tail,copyInput,failed⟩ := fault
      rw [← bufs] at failed
      have returned := send_copy_error_on_stream conn openWrite openPeer port room positive alloc failed
      have empty := write_packet_exhausted (raw.trans returned) (fun _ _ => released) run
      change answers = _ at granted
      rcases copyInput with copyInput | copyInput
      · exact .inr ⟨.copyFault,credit,by simp [granted,copyInput,empty,ReadyFailure.answers]⟩
      · exact .inr ⟨.copyFaultAt,credit,by simp [granted,copyInput,empty,ReadyFailure.answers]⟩
    · obtain ⟨err,kind,failed⟩ := invalid
      rw [← bufs] at failed
      exact (refuse kind (send_packet_input_stop_on_stream conn openWrite openPeer port room positive
        (.inr ⟨_,alloc,failed⟩))).elim
  · have returned := send_allocation_error_on_stream conn openWrite openPeer port room positive alloc
    have empty := write_packet_exhausted (raw.trans returned) (fun _ _ => released) run
    have casesErr : err = Errno.ENOMEM := by simpa using member
    change answers = _ at input
    rw [empty] at input
    subst casesErr
    exact .inr ⟨.noMemory,credit,input⟩
  · exact (refuse kind (send_packet_input_stop_on_stream conn openWrite openPeer port room positive (.inl invalid))).elim

end ProvableZdr.Gate.Contracts.Wire
