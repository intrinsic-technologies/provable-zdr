import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Proof.BootModel
import ProvableZdr.Gate.Contracts.Wire.SendPacket
import ProvableZdr.Gate.Contracts.Wire.Frames
import LinuxUserProofs.VM.DescriptorAccess
import LinuxUserProofs.Step.Tasks
import ProvableZdr.Gate.LinuxLemmas.Socket

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser Spec Spec.Gate Proof

private theorem byte_agrees {sp : AddressSpace} {backing a byte}
    (found : sp.readByte? backing .read a = some byte) : sp.readByte backing a = byte := by
  unfold AddressSpace.readByte? at found
  cases resolve : sp.resolve a with
  | none => simp [resolve] at found
  | some entry =>
    rcases entry with ⟨mapping,page,offset⟩
    cases allowed : mapping.permissions.allows .read <;>
      simp [resolve, allowed] at found <;> simp [AddressSpace.readByte, resolve, found]

private theorem full_prefix (sp : AddressSpace) (backing : BackingStore) (a n : Nat)
    (full : (sp.readPrefix backing .read a n).bytes.length = n) :
    (sp.readPrefix backing .read a n).bytes = (List.range n).map (fun i => sp.readByte backing (a+i)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases user : AddressSpace.isUserAddress a
    · simp [AddressSpace.readPrefix, user] at full
    cases byte : sp.readByte? backing .read a with
    | none => simp [AddressSpace.readPrefix, user, byte] at full
    | some x =>
      simp [AddressSpace.readPrefix, user, byte] at full
      simp only [AddressSpace.readPrefix, user, Bool.not_true, Bool.false_eq_true, ↓reduceIte, byte,
        ih (a+1) full, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
        byte_agrees byte, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 i]

/-- The frozen memory observation and a successful LinuxUser gather read the
same address space. The suffix address is the kernel iterator's completed
count, and the equality includes the exact order of the packet bytes. -/
theorem readBytes_slice {s : KernelState} {task : Task} {sp : AddressSpace} {base : Nat}
    {wire : ByteArray} {off count : Nat} {bs : List UInt8}
    (tid : s.external.task? pid1 = some task) (space : s.external.space? task.space = some sp)
    (stored : bytesAt s base wire) (limit : off + count ≤ wire.size)
    (read : sp.readBytes s.external.backing (base + off) count = some bs) :
    octets bs = wire.extract off (off+count) := by
  unfold bytesAt memory at stored
  simp only [tid, space, bind, Option.bind] at stored
  generalize eq : sp.readPrefix s.external.backing .read base wire.size = pref at stored
  have full : pref.bytes.length = wire.size := by
    by_cases eqLen : pref.bytes.length = wire.size
    · exact eqLen
    · simp [eqLen, guard, failure, Alternative.failure] at stored
  have allBytes : octets pref.bytes = wire := by
    simpa [full, guard, pure, bind, Option.bind] using stored
  rw [← eq] at full allBytes
  rw [full_prefix sp _ _ _ full] at allBytes
  have copied : (List.range count).map (fun i => sp.readByte s.external.backing (base+off+i)) = bs := by
    by_cases available : sp.accessiblePrefix s.external.backing .read (base+off) count = count
    · simpa [AddressSpace.readBytes, available, guard, pure, bind, Option.bind] using read
    · simp [AddressSpace.readBytes, available, guard, failure, Alternative.failure, bind, Option.bind] at read
  rw [← copied]
  have fullList := congrArg (fun b : ByteArray => b.data.toList) allBytes
  simp only [octets, List.toList_toArray] at fullList
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [octets, List.toList_toArray, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, ← fullList]
  apply List.ext_getElem
  · simp; omega
  · intro i hi hi'
    simp [Nat.add_assoc]

open LinuxUser.Syscalls LinuxUser.Syscalls.Socket.Message

/-- Successful single-buffer copy on the pending release write. The result
comes from the actual retained address space at the advanced iterator address. -/
theorem gather_frame_slice {h e c w pre issued old ch f next b j}
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    {task : Task} {sp : AddressSpace} (tid : e.before.external.task? pid1 = some task)
    (space : e.before.external.space? task.space = some sp)
    {kernel : KernelData} (backing : kernel.backing = e.before.external.backing)
    (selected : kernel.currentSpace? = some sp)
    {off count : Nat} (positive : 0 < count) (limit : off + count ≤ f.encode.size)
    (full : sp.accessiblePrefix e.before.external.backing .read (0x5510e1+off) count = count)
    (rest : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ∃ bytes : List UInt8, (gather (Syscalls.Files.advanceBuffers [⟨0x5510e1,f.encode.size⟩] off) count).run
      ⟨kernel,.ok :: rest,[],growths,cpu⟩ =
      .ok (some bytes, ⟨kernel,rest,[],growths,cpu⟩) ∧
      octets bytes = f.encode.extract off (off+count) := by
  let addr := 0x5510e1+off
  let bytes := (List.range count).map fun i => sp.readByte e.before.external.backing (addr+i)
  have read : sp.readBytes e.before.external.backing addr count = some bytes := by
    simp [AddressSpace.readBytes, addr, full, guard, bind, Option.bind, pure, bytes]
  refine ⟨bytes, ?_, readBytes_slice tid space p.source limit read⟩
  let ctx : Context := ⟨kernel,.ok :: rest,[],growths,cpu⟩
  have srun : getAddressSpace.run ctx = .ok (sp,ctx) := by
    simp [getAddressSpace, StateT.run_bind, ctx, selected]; rfl
  have access := LinuxUserProofs.VM.checkUserAccess_run kernel sp .read addr count
    (.ok :: rest) (growths := growths) (cpu := cpu) selected (backing ▸ full)
  change (checkUserAccess .read addr count).run ctx = .ok ((),ctx) at access
  have room : count ≤ f.encode.size - off := by omega
  have inRange : AddressSpace.isUserRange addr count = true := by
    have fits := p.prepared.fits
    have top : off + count ≤ 8 + f.body.size := (wire_size f) ▸ limit
    have ceiling : addr + count ≤ AddressSpace.userAddressLimit := by
      change 0x5510e1 + off + count ≤ 140737488351232
      omega
    simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  have leftNonzero : f.encode.size - off ≠ 0 := by omega
  have raw : (Syscalls.Files.readBuffers [⟨addr,f.encode.size-off⟩] count).run ctx = .ok (some bytes,ctx) := by
    simp [Syscalls.Files.readBuffers, List.forIn_cons, StateT.run_bind, ok_bind, Nat.ne_of_gt positive,
      Nat.min_eq_left room, leftNonzero, access, srun, inRange, show ctx.kernel.backing = e.before.external.backing from backing,
      read]
    rfl
  have inside : off < f.encode.size := by omega
  change (gather _ count).run ctx = _
  simp only [Syscalls.Files.advanceBuffers, inside, ↓reduceIte]
  change (gather [⟨addr,f.encode.size-off⟩] count).run ctx = _
  simp [gather, peekAnswers, StateT.run_bind, raw, ok_bind, Nat.ne_of_gt positive, readSucceedsOr, readAnswer, ctx]
  rfl

open LinuxUser.Socket LinuxUser.Syscalls.Socket

/-- A handler evaluation with a stream emission from the indicated frame offset. -/
def FramePacket (kernel : KernelData) (iter : SocketTransfer) (id : SocketId) (peer : VsockAddress)
    (q : VsockStream) (rest : List Answer) (growths : Option (List (AddressSpaceId × Nat)))
    (cpu : CpuInfo) (handler : SysM Outcome) (f : Frame) (offset : Nat) : Prop :=
    let n := min iter.remaining q.sendSpace
    let stop := offset + n
    let advanced := advance iter n
    ∃ bytes, octets bytes = f.encode.extract offset stop ∧
      let st := VsockState.connected peer {q with sendSpace := q.sendSpace - n}
      let sent : Context := ⟨kernel.modifySocket id ({· with protocolState := .vsock st}),
        rest,[.socketOutput id (.stream bytes)],growths,cpu⟩
      handler.run ⟨kernel,.value 0 :: .ok :: rest,[],growths,cpu⟩ =
        if advanced.remaining = 0 then .ok (.returns (BitVec.ofNat 64 advanced.completed), sent)
        else (waitForCredit advanced).run sent

/-- On successful packet allocation and accessible user memory, the actual
send handler emits the slice of the issuing frame at its current iterator.
A credit-limited send continues from the advanced iterator. -/
theorem send_frame_packet_on_stream {h e c w pre issued old ch f next b j}
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    {iter : SocketTransfer} {sock : LinuxUser.Socket} {peer : VsockAddress} {q : VsockStream}
    {kernel : KernelData} (backing : kernel.backing = e.before.external.backing)
    (rest : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (conn : Connected ⟨kernel,.value 0 :: .ok :: rest,[],growths,cpu⟩ iter ch.socket sock peer q)
    (bufs : iter.buffers = Syscalls.Files.advanceBuffers [⟨0x5510e1,f.encode.size⟩] iter.completed)
    (size : iter.completed + iter.remaining = f.encode.size)
    (socketOpen : sock.shutdown.write = false) (peerOpen : q.peerReadShut = false)
    (port : (peer.port == -1) = false) (positive : 0 < min iter.remaining q.sendSpace)
    {task : Task} {sp : AddressSpace} (tid : e.before.external.task? pid1 = some task)
    (space : e.before.external.space? task.space = some sp) (selected : kernel.currentSpace? = some sp)
    (full : sp.accessiblePrefix e.before.external.backing .read (0x5510e1+iter.completed)
      (min iter.remaining q.sendSpace) = min iter.remaining q.sendSpace) :
    FramePacket kernel iter ch.socket peer q rest growths cpu (Vsock.send iter) f iter.completed := by
  unfold FramePacket
  intro n stop advanced
  have limit : stop ≤ f.encode.size := by dsimp [stop,n]; omega
  have room : iter.remaining ≤ vsockMaxPacket := by
    have bound := packet_bound f (public_frame_bound p.prepared.authorized.public)
    omega
  obtain ⟨bytes, copy, slice⟩ := gather_frame_slice p tid space backing selected positive limit full rest growths cpu
  rw [← bufs] at copy
  refine ⟨bytes,slice,?_⟩
  exact send_packet_on_stream conn socketOpen peerOpen port room positive
    (allocated := ⟨kernel,.ok :: rest,[],growths,cpu⟩) rfl copy

/-- Temporary kernel selection used by the .asCurrent branch of resumeStep. -/
def resumeKernel (kernel : KernelData) (task : Task) (entry : SyscallEntry) : KernelData :=
  {kernel with current := some pid1}.setTask pid1 {task with phase := .syscall entry}

/-- Resolve the initial write from PID 1's current descriptor table through
the open file to the connected session peer. -/
theorem initial_session_socket {s answers u es c ch}
    (fd : SessionFd.call ch installed ⟨s,.reply answers,u,es⟩ c)
    (pid : c.tid = pid1) (current : s.external.current = some pid1) :
    ∃ table desc file sock peer q, s.external.currentFileTable? = some table ∧
      table.descriptors.get? (c.args.arg1.setWidth 32).toNat = some desc ∧
      desc.openFileId = ch.ofd ∧ s.external.openFiles.openFiles.get? desc.openFileId = some file ∧
      (Edge.mk s (.reply answers) u es).callFile c = some file ∧
      file.target = .socket ch.socket ∧ s.external.socket? ch.socket = some sock ∧
      sock.protocolState = .vsock (.connected peer q) ∧ peer.cid.toNat = 3 ∧ peer.port.toNat = 5000 := by
  obtain ⟨_,id,file,called,socket,remote⟩ := fd
  have observed := called
  change descriptorId s c.tid _ = some ch.ofd at id
  change LinuxUserPrelude.descriptorFile? s c.tid _ = some file at called
  rw [pid] at id called
  unfold descriptorId at id
  obtain ⟨task,found,tab⟩ := Option.bind_eq_some_iff.mp id
  obtain ⟨table,tableFound,ent⟩ := Option.bind_eq_some_iff.mp tab
  obtain ⟨desc,descFound,same⟩ := Option.bind_eq_some_iff.mp ent
  have opened : s.external.openFiles.openFiles.get? desc.openFileId = some file := by
    simpa only [LinuxUserPrelude.descriptorFile?,found,tableFound,descFound,bind,Option.bind] using called
  have target : file.target = .socket ch.socket := by
    cases ht : file.target <;> simp [installed,vsockAPI,ht] at socket <;> simp_all
  rw [LinuxLemmas.peer_eq] at remote
  change ((s.external.socketForTarget? file.target).bind (fun sk =>
    sk.vsockState?.bind fun state => match state with
    | .connected peer _ => some (peer.cid.toNat,peer.port.toNat)
    | _ => none)) = some (3,5000) at remote
  rw [target] at remote
  obtain ⟨sock,lookup,state⟩ := Option.bind_eq_some_iff.mp remote
  obtain ⟨vs,protocol,address⟩ := Option.bind_eq_some_iff.mp state
  cases vs <;> try contradiction
  case connected peer q =>
    have prot : sock.protocolState = .vsock (.connected peer q) := by
      cases ht : sock.protocolState <;> simp [LinuxUser.Socket.vsockState?,ht] at protocol <;> simp_all
    exact ⟨table,desc,file,sock,peer,q,by simp [KernelData.currentFileTable?,KernelData.currentTask?,current,found,tableFound],
      descFound,Option.some.inj same,opened,observed,target,lookup,prot,Prod.mk.inj (Option.some.inj address)⟩

/-- Resolve the socket from the blocked write's retained open description.
The temporary selection made by resumeStep preserves the open file and peer. -/
theorem resume_session_socket {h e c w pre issued old ch f next b j}
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    {answers task entry iter} (resume : e.decision = .resume pid1 answers)
    (tid : e.before.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.send iter))))
    (rest : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ∃ sock peer q, Connected ⟨resumeKernel e.before.external task entry,.value 0 :: .ok :: rest,[],growths,cpu⟩
      iter ch.socket sock peer q ∧ peer.cid.toNat = 3 ∧ peer.port.toNat = 5000 := by
  obtain ⟨_,_,file,found,id,remote⟩ := p.fd
  have opened : e.before.external.openFiles.openFiles.get? iter.file = some file := by
    simpa [Edge.callFile, resume, tid, Task.heldWait, blocked, Wait.references, SocketWait.references,
      bind, Option.bind] using found
  have target : file.target = .socket ch.socket := by
    cases ht : file.target <;> simp [installed, vsockAPI, ht] at id <;> simp_all
  rw [LinuxLemmas.peer_eq] at remote
  change ((e.before.external.socketForTarget? file.target).bind (fun s =>
    s.vsockState?.bind fun state => match state with
    | .connected peer _ => some (peer.cid.toNat, peer.port.toNat)
    | _ => none)) = some (3,5000) at remote
  rw [target] at remote
  obtain ⟨sock,lookup,state⟩ := Option.bind_eq_some_iff.mp remote
  obtain ⟨vs,protocol,address⟩ := Option.bind_eq_some_iff.mp state
  cases vs <;> try contradiction
  case connected peer q =>
    have pair := Option.some.inj address
    have prot : sock.protocolState = .vsock (.connected peer q) := by
      cases ht : sock.protocolState <;> simp [LinuxUser.Socket.vsockState?, ht] at protocol <;> simp_all
    exact ⟨sock,peer,q,⟨⟨file,opened,target⟩,lookup,prot⟩,Prod.mk.inj pair⟩

end ProvableZdr.Gate.Contracts.Wire
