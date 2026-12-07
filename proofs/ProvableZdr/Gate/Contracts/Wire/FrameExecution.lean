import ProvableZdr.Gate.Contracts.Wire.FrameBuffer
import ProvableZdr.Gate.Contracts.Wire.ReadyReply

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- A full-credit scalar write emits the complete authorized frame, including
when the actual user copy spans multiple pages. -/
theorem frame_full_execution_on_open {h e c w pre issued old ch f next b j}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    {caller : KernelData.PendingSyscall e.before.external pid1}
    (number : Engine.syscallNumber caller.entry.context = 1) (args : Engine.syscallArguments caller.entry.context = c.args)
    (fd : WritableSocket e.before.external c.args ch.socket) {sock peer q}
    (found : e.before.external.socket? ch.socket = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (writeOpen : sock.shutdown.write = false)
    (peerOpen : q.peerReadShut = false) (port : (peer.port == -1) = false)
    (credit : f.encode.size ≤ q.sendSpace) :
    Syscalls.execute e.before.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) readyAnswers (Engine.cpuInfo P) =
      .ok ⟨.returns (BitVec.ofNat 64 f.encode.size),sentKernel e.before.external ch.socket peer q f.encode.size,
        [.socketOutput ch.socket (.stream f.encode.toList)]⟩ := by
  obtain ⟨table,ent,file,tab,desc,opened,target,perm⟩ := fd
  let it := writeIterator c.args ent file
  have task : e.before.external.task? pid1 = some caller.task := Option.get_mem caller.present
  obtain ⟨sp,vm,ranges⟩ := frame_buffer inv p
  have space : e.before.external.space? caller.task.space = some sp := inv.endpoint.refined.machine.images.taskSpace caller.task task ▸ vm
  have current : e.before.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,caller.selected,task,space]
  obtain ⟨len,bufs,range⟩ := frame_iterator p ent file
  change it.remaining = f.encode.size at len
  have count : min it.remaining q.sendSpace = f.encode.size := by rw [len,Nat.min_eq_left credit]
  have positive : 0 < f.encode.size := by have := wire_size f; omega
  have conn : Connected ⟨e.before.external,[.value 0,.ok],[],some [],Engine.cpuInfo P⟩ it ch.socket sock peer q :=
    ⟨⟨file,opened,target⟩,found,connected⟩
  obtain ⟨bytes,copy,packet⟩ := send_frame_packet_on_stream p (iter := it) rfl [] (some []) (Engine.cpuInfo P) conn
    (by rw [bufs]; rfl) (by change 0 + it.remaining = _; simpa only [Nat.zero_add] using len)
    writeOpen peerOpen port (count ▸ positive) task space current
    (by rw [count]; exact ranges 0 _ (by omega))
  have exactBytes : bytes = f.encode.toList := by
    have full : octets bytes = f.encode := by
      simpa only [count,show it.completed = 0 from rfl,Nat.zero_add,ByteArray.extract_zero_size] using copy
    simpa [octets,bytes_list] using congrArg ByteArray.toList full
  have done : (advance it f.encode.size).remaining = 0 := by
    change it.remaining - f.encode.size = 0
    rw [len,Nat.sub_self]
  have total : (advance it f.encode.size).completed = f.encode.size := Nat.zero_add _
  simp only [count,done,ite_true,total,exactBytes] at packet
  rw [number,args]
  apply execute_write_socket tab desc opened target perm current range found connected packet
  intro _ _
  have clean : VM.NoKvm (sentKernel e.before.external ch.socket peer q f.encode.size) :=
    ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
  exact ⟨clean.allKvmReferenced,by
    change e.before.external.currentTask?.isSome = true
    simp [KernelData.currentTask?,caller.selected,task]⟩

end ProvableZdr.Gate.Contracts.Wire
