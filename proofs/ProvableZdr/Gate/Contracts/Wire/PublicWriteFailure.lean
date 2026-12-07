import ProvableZdr.Gate.Contracts.Wire.ReadyFailure
import ProvableZdr.Gate.Contracts.Wire.FrameBuffer

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket.Message LinuxUserProofs

/-- The measured frame slice is a user range. -/
theorem frame_range {n : Nat} (small : n ≤ 13889) : AddressSpace.isUserRange 0x5510e1 n = true := by
  simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]
  change 5574881 ≤ 140737488351232 ∧ n ≤ 140737488351232 - 5574881
  omega

/-- Evaluate an allocation refusal or copy fault over the whole frame buffer, including page boundaries. -/
theorem public_failure_execution_on_open (fault : ReadyFailure) {h w c pre issued old ch f next b j} {e : Edge}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    {caller : KernelData.PendingSyscall e.before.external pid1}
    (number : Engine.syscallNumber caller.entry.context = 1) (args : Engine.syscallArguments caller.entry.context = c.args)
    (fd : WritableSocket e.before.external c.args ch.socket) {sock peer q}
    (found : e.before.external.socket? ch.socket = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (writeOpen : sock.shutdown.write = false)
    (peerOpen : q.peerReadShut = false) (port : (peer.port == -1) = false)
    (credit : 0 < q.sendSpace) :
    execute e.before.external (Engine.syscallNumber caller.entry.context) (Engine.syscallArguments caller.entry.context)
      fault.answers (Engine.cpuInfo P) = .ok ⟨.returns fault.errno.result,e.before.external,[]⟩ := by
  obtain ⟨table,desc,file,tab,descriptor,opened,target,writable⟩ := fd
  let iter := writeIterator c.args desc file
  let cpu := Engine.cpuInfo P
  let k := e.before.external
  have task : k.task? pid1 = some caller.task := Option.get_mem caller.present
  have layout := inv.endpoint.refined.machine.images
  let n := min iter.remaining q.sendSpace
  obtain ⟨len,bufs,range⟩ := frame_iterator p desc file
  change iter.remaining = f.encode.size at len
  have body := public_frame_bound p.prepared.authorized.public
  have size := wire_size f
  have room : n ≤ f.encode.size := len ▸ Nat.min_le_left _ _
  have positive : 0 < n := Nat.lt_min.mpr ⟨by omega,credit⟩
  obtain ⟨sp,vm,window⟩ := frame_buffer inv p
  have full := window 0 n (by omega)
  have cur : k.currentTask? = some caller.task := by
    have cur : k.current = some pid1 := caller.selected
    simp [KernelData.currentTask?,cur,task]
  have active : k.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,cur,layout.taskSpace caller.task task,vm,k]
  have conn (ans : List Answer) : Connected ⟨k,ans,[],some [],cpu⟩ iter ch.socket sock peer q :=
    ⟨⟨file,opened,target⟩,found,connected⟩
  have small : iter.remaining ≤ LinuxUser.Socket.vsockMaxPacket := by change iter.remaining ≤ 65536; omega
  have routed : peer.port ≠ 4294967295#32 := by simpa using port
  rw [number,args]
  apply execute_write_socket tab descriptor opened target writable active range found connected
  · cases fault with
    | noMemory =>
      exact send_allocation_error_on_stream (conn _) writeOpen peerOpen routed small positive
        (err := .ENOMEM) rfl
    | copyFault =>
      apply send_copy_error_on_stream (conn _) writeOpen peerOpen routed small positive (allocated := ⟨k,[.error .EFAULT],[],some [],cpu⟩) rfl
      rw [bufs]
      exact mapped_gather_fault [] cpu active positive room (frame_range (by omega)) full
    | copyFaultAt =>
      apply send_copy_error_on_stream (conn _) writeOpen peerOpen routed small positive (allocated := ⟨k,[.error .EFAULT,.value 0],[],some [],cpu⟩) rfl
      rw [bufs]
      exact mapped_gather_fault [.value 0] cpu active positive room (frame_range (by omega)) full
  · exact fun _ _ => ⟨inv.endpoint.noKvm.allKvmReferenced,by change k.currentTask?.isSome = true; rw [cur]; rfl⟩

end ProvableZdr.Gate.Contracts.Wire
