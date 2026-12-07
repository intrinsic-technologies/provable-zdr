import ProvableZdr.Gate.Contracts.Wire.FrameExecution
import ProvableZdr.Gate.Contracts.Wire.ReadyCredit

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket.Message

/-- On a nonblocking scalar write, insufficient credit returns the visible
prefix count. At byte zero the same branch returns EAGAIN without a packet. -/
theorem frame_nonblocking_write_on_open {h e c w pre issued old ch f next b j}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    {caller : KernelData.PendingSyscall e.before.external pid1}
    (number : Engine.syscallNumber caller.entry.context = 1) (args : Engine.syscallArguments caller.entry.context = c.args)
    {table desc file sock peer q} (tab : e.before.external.currentFileTable? = some table)
    (lookup : table.descriptors.get? (c.args.arg1.setWidth 32).toNat = some desc)
    (opened : e.before.external.openFiles.openFiles.get? desc.openFileId = some file) (target : file.target = .socket ch.socket)
    (writable : file.writable?.isSome = true) (nonblock : file.hasFlag Files.OpenFlags.O_NONBLOCK = true)
    (found : e.before.external.socket? ch.socket = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (openWrite : sock.shutdown.write = false)
    (openPeer : q.peerReadShut = false) (port : (peer.port == -1) = false)
    (short : q.sendSpace < f.encode.size) :
    let n := q.sendSpace
    let v := if n = 0 then Errno.EAGAIN.result else BitVec.ofNat 64 n
    let base := if n = 0 then e.before.external else sentKernel e.before.external ch.socket peer q n
    ∃ bytes, octets bytes = f.encode.extract 0 n ∧
      execute e.before.external (Engine.syscallNumber caller.entry.context) (Engine.syscallArguments caller.entry.context)
        (if n = 0 then [] else readyAnswers) (Engine.cpuInfo P) =
          .ok ⟨.returns v,base,if n = 0 then [] else [.socketOutput ch.socket (.stream bytes)]⟩ := by
  dsimp only
  let iter := writeIterator c.args desc file
  obtain ⟨length,bufs,range⟩ := frame_iterator p desc file
  change iter.remaining = f.encode.size at length
  have flags : (iter.flags &&& MSG_DONTWAIT != 0) = true := by
    change (effectiveFlags file 0 &&& MSG_DONTWAIT != 0) = true
    rw [effectiveFlags,ite_eq_left nonblock]; decide
  have task : e.before.external.task? pid1 = some caller.task := Option.get_mem caller.present
  obtain ⟨sp,vm,mapped⟩ := frame_buffer inv p
  have space : e.before.external.space? caller.task.space = some sp :=
    inv.endpoint.refined.machine.images.taskSpace caller.task task ▸ vm
  have selected : e.before.external.currentTask?.isSome = true := by simp [KernelData.currentTask?,caller.selected,task]
  have cur : e.before.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,caller.selected,task,space]
  let cpu := Engine.cpuInfo P
  have conn (a : List Answer) : Connected ⟨e.before.external,a,[],some [],cpu⟩ iter ch.socket sock peer q :=
    ⟨⟨file,opened,target⟩,found,connected⟩
  rw [number,args]
  by_cases zero : q.sendSpace = 0
  · simp only [zero,ite_true]
    refine ⟨[],by simp [octets]; rfl,?_⟩
    apply execute_write_socket tab lookup opened target writable cur range found connected _
      (fun _ _ => ⟨inv.endpoint.noKvm.allKvmReferenced,selected⟩)
    rw [send_no_credit_on_stream (conn []) openWrite openPeer (by simpa using port) (by omega) zero]
    simp only [waitForCredit,flags,ite_true,show iter.completed = 0 from rfl,beq_self_eq_true]; rfl
  · simp only [ite_eq_right zero]
    have n := Nat.pos_of_ne_zero zero
    have count : min iter.remaining q.sendSpace = q.sendSpace := Nat.min_eq_right (by omega)
    obtain ⟨bytes,copy,packet⟩ := send_frame_packet_on_stream p (iter := iter) rfl [] (some []) cpu
      (conn _) (by rw [bufs]; rfl) (by change 0 + iter.remaining = _; omega) openWrite openPeer port
      (by rw [count]; exact n) task space cur (by rw [count]; exact mapped 0 _ (by omega))
    have noneLeft : (advance iter q.sendSpace).remaining ≠ 0 := by change iter.remaining - q.sendSpace ≠ 0; omega
    simp only [count,ite_eq_right noneLeft] at packet
    refine ⟨bytes,by simpa only [count,show iter.completed = 0 from rfl,Nat.zero_add] using copy,?_⟩
    apply execute_write_socket tab lookup opened target writable cur range found connected _
      (fun _ _ => ⟨(show VM.NoKvm (sentKernel e.before.external ch.socket peer q q.sendSpace) from
        ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩).allKvmReferenced,selected⟩)
    apply packet.trans
    have endFlags : ((advance iter q.sendSpace).flags &&& MSG_DONTWAIT != 0) = true := flags
    have total : (advance iter q.sendSpace).completed = q.sendSpace := Nat.zero_add _
    simp only [waitForCredit,endFlags,ite_true,total,beq_eq_false_iff_ne.mpr zero]; rfl

end ProvableZdr.Gate.Contracts.Wire
