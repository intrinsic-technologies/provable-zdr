import ProvableZdr.Gate.Contracts.Wire.ReadyReply
import ProvableZdr.Gate.Contracts.Wire.FrameBuffer
import ProvableZdr.Gate.Contracts.Wire.CreditBlockReply

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket.Message LinuxUserProofs

/-- Waiting for additional credit retains the original entry and the advanced
iterator. This computation also covers a wait before the first byte. -/
theorem block_on_credit {ctx : Context} {task : Task} {entry : SyscallEntry} (it : SocketTransfer)
    (current : ctx.kernel.current = some pid1) (found : ctx.kernel.currentTask? = some task)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (blocking : it.flags &&& MSG_DONTWAIT = 0) :
    (waitForCredit it).run ctx = .ok (.blocked,{ctx with kernel := ctx.kernel.setTask pid1 {task with phase := .blocked entry (.socket (.vsock (.send it)))}}) := by
  have getTask : getCurrentTask.run ctx = .ok (task,ctx) := by
    simp [getCurrentTask,StateT.run_bind,found]; rfl
  have getTid : getCurrent.run ctx = .ok (pid1,ctx) := by
    simp [getCurrent,StateT.run_bind,current]; rfl
  simp [waitForCredit,blocking,StateT.run_bind,getTask,ok_bind,quiet,block,getSyscallEntry,
    phase,modifyCurrentTask,getTid]
  rfl

/-- A writable blocking description resolved by the scalar write. -/
structure ReadyFd (k : KernelData) (args : RawArguments) (ch : SessionFd) where
  table : FileTable
  entry : DescriptorEntry
  file : OpenFile
  tab : k.currentFileTable? = some table
  descriptor : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry
  opened : k.openFiles.openFiles.get? entry.openFileId = some file
  ofd : entry.openFileId = ch.ofd
  target : file.target = .socket ch.socket
  writable : file.writable?.isSome = true
  blocking : file.hasFlag Files.OpenFlags.O_NONBLOCK = false

private theorem scalar_blocking {k args ch} (fd : ReadyFd k args ch) :
    (writeIterator args fd.entry fd.file).flags &&& MSG_DONTWAIT = 0 := by
  change effectiveFlags fd.file 0 &&& MSG_DONTWAIT = 0
  simp [effectiveFlags,fd.blocking]

/-- A first frame write blocks at the exact credit boundary. Zero credit
skips packet allocation and copying, and positive credit emits one prefix. -/
theorem frame_short_execution_on_open {h w c pre issued old ch f next b j} {e : Edge}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    {caller : KernelData.PendingSyscall e.before.external pid1}
    (number : Engine.syscallNumber caller.entry.context = 1) (args : Engine.syscallArguments caller.entry.context = c.args)
    (fd : ReadyFd e.before.external c.args ch) {sock peer q}
    (found : e.before.external.socket? ch.socket = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (writeOpen : sock.shutdown.write = false)
    (peerOpen : q.peerReadShut = false) (port : (peer.port == -1) = false)
    (short : q.sendSpace < f.encode.size) :
    let n := q.sendSpace
    let iter := writeIterator c.args fd.entry fd.file
    let it := if n = 0 then iter else advance iter n
    let base := if n = 0 then e.before.external else sentKernel e.before.external ch.socket peer q n
    let answers := if n = 0 then [] else readyAnswers
    ∃ bytes, octets bytes = f.encode.extract 0 n ∧
      Syscalls.execute e.before.external (Engine.syscallNumber caller.entry.context)
        (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) =
        .ok ⟨.blocked,base.setTask pid1 {caller.task with phase := .blocked caller.entry (.socket (.vsock (.send it)))},
          if n = 0 then [] else [.socketOutput ch.socket (.stream bytes)]⟩ := by
  dsimp only
  rw [number,args]
  let iter := writeIterator c.args fd.entry fd.file
  have task : e.before.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have selected : e.before.external.currentTask? = some caller.task := by simp [KernelData.currentTask?,caller.selected,task]
  have phase := Cleanup.phase_of_pending caller
  have quiet := inv.endpoint.pid1Quiet.not_pending task
  obtain ⟨len,bufs,range⟩ := frame_iterator p fd.entry fd.file
  change iter.remaining = f.encode.size at len
  let cpu := Engine.cpuInfo P
  have conn (ans : List Answer) : Connected ⟨e.before.external,ans,[],some [],cpu⟩ iter ch.socket sock peer q :=
    ⟨⟨fd.file,fd.opened,fd.target⟩,found,connected⟩
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨sp,vm,mapped⟩ := frame_buffer inv p
  have space : e.before.external.space? caller.task.space = some sp := layout.taskSpace caller.task task ▸ vm
  have active : e.before.external.currentSpace? = some sp := by simp [KernelData.currentSpace?,selected,space]
  by_cases zero : q.sendSpace = 0
  · simp only [zero,ite_true]
    refine ⟨[],by simp [octets]; rfl,?_⟩
    apply execute_write_socket fd.tab fd.descriptor fd.opened fd.target fd.writable active range found connected _ (by intro v eq; cases eq)
    rw [send_no_credit_on_stream (conn []) writeOpen peerOpen (by simpa using port) (by rw [len]; omega) zero]
    exact block_on_credit (ctx := ⟨e.before.external,[],[],some [],cpu⟩) iter caller.selected selected phase quiet (scalar_blocking fd)
  · simp only [ite_eq_right zero]
    have pos := Nat.pos_of_ne_zero zero
    have small : min iter.remaining q.sendSpace = q.sendSpace := Nat.min_eq_right (len ▸ Nat.le_of_lt short)
    have full := mapped 0 q.sendSpace (by omega)
    have buffers : iter.buffers = Files.advanceBuffers [⟨0x5510e1,f.encode.size⟩] iter.completed := by
      rw [bufs]; rfl
    obtain ⟨bytes,copy,packet⟩ := send_frame_packet_on_stream p (iter := iter) rfl [] (some []) cpu
      (conn _) buffers (by change 0 + iter.remaining = _; omega) writeOpen peerOpen port
      (by rw [small]; exact pos) task space active (by simpa only [small,show iter.completed = 0 from rfl,Nat.add_zero] using full)
    refine ⟨bytes,by simpa only [small,Nat.zero_add,show iter.completed = 0 from rfl] using copy,?_⟩
    apply execute_write_socket fd.tab fd.descriptor fd.opened fd.target fd.writable active range found connected _ (by intro v eq; cases eq)
    have left : (advance iter q.sendSpace).remaining ≠ 0 := by change iter.remaining - q.sendSpace ≠ 0; omega
    simp only [small,ite_eq_right left] at packet
    exact packet.trans (block_on_credit (ctx := ⟨sentKernel e.before.external ch.socket peer q q.sendSpace,[],[.socketOutput ch.socket (.stream bytes)],some [],cpu⟩) (advance iter q.sendSpace) caller.selected selected phase quiet (scalar_blocking fd))

end ProvableZdr.Gate.Contracts.Wire
