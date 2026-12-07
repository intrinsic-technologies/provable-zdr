import ProvableZdr.Llama2c.Pipe.Mapped
import ProvableZdr.Llama2c.Pipe.Range
import ProvableZdr.Llama2c.Pipe.Read
import ProvableZdr.Llama2c.Pipe.Reply
import ProvableZdr.Llama2c.Pipe.Write

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files Spec Spec.Llama2c Spec.Llama2c

/-- Discharge the copy-stop alternative with the mapped one- or two-iovec gather.
Client code can use the same packet theorem at each remaining oracle suffix. -/
theorem mapped_write_result {ctx : Context} {id q buffers n result}
    (all : WriteResult ctx id q buffers n result)
    {bytes : List UInt8} {segments : Nat}
    (mapped : ∀ tail fault,
      (readBuffers buffers n fault).run {ctx with answers := tail} =
        gatherPacket bytes segments fault {ctx with answers := tail}) :
    (∃ e, result = .error (.input e)) ∨
    ∃ o t, result = .ok (o,t) ∧ ShortWrite id q n o t := by
  cases result with
  | ok pair => obtain ⟨o,t⟩ := pair; exact .inr ⟨_, _, rfl, all⟩
  | error why =>
    rcases all with ⟨e, rfl⟩ | ⟨tail, fault, h⟩
    · exact .inl ⟨_, rfl⟩
    · rw [mapped] at h
      cases fault with
      | none => cases h
      | some i =>
        by_cases inRange : i < segments <;> simp [gatherPacket, inRange] at h
        exact .inl ⟨_, congrArg Except.error h.symm⟩

/-- Even an errno response or partial stdio flush meets the frozen state's bound:
a successful short pipe request has charged its full size before the call. -/
theorem sink_bounded_after {id q n o t} (write : ShortWrite id q n o t)
    (packed : Packed q) (pos : 0 < n) (small : n ≤ LinuxUser.Pipe.pageSize)
    (budget : queued q + n ≤ outMax) (s : KernelState) (store : s.external = t.kernel) :
    (pipeBytes s id).length ≤ outMax := by
  obtain ⟨_, next, _, lookup, _, ⟨_, grew⟩ | ⟨_, unchanged⟩⟩ := write.account packed pos small
  all_goals
    have found : s.external.pipe? id = some next := store ▸ lookup
    rw [← queued_eq found]
    omega

/-- A zero-length scalar write returns before testing the sink or consuming any answers. -/
theorem scalar_zero (ctx : Context) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (address : BitVec 64) : (Syscalls.Pipe.write file opened id address 0).run ctx = .ok (.returns 0,ctx) := rfl

/-- Empty and failed imports bypass pipe transfer in both directions. A stop while
importing the user array propagates to the syscall wrapper. -/
theorem vector_import {ctx t : Context} {file : OpenFileId} {opened : OpenFile} {id : PipeId}
    {address : BitVec 64} {count : BitVec 32} (writing : Bool) :
    let read := (importUserIovecs address count.toNat).run ctx
    let run := (Syscalls.Pipe.vector file opened id address count writing).run ctx
    (read = .ok (.empty,t) → run = .ok (.returns 0,t)) ∧
    (∀ e, read = .ok (.failed e,t) → run = .ok (.returns e.result,t)) ∧
    (∀ stop, read = .error stop → run = .error stop) := by
  dsimp only
  refine ⟨fun h => ?_, fun e h => ?_, fun e h => ?_⟩ <;>
    unfold Syscalls.Pipe.vector <;> rw [StateT.run_bind, h] <;> rfl

/-- A mapped first iovec admits a complete vector reply in either direction. Musl uses
the stack array with one or two entries. A fault on the first entry precedes access to
the pipe and to the other user buffers. The import checks the first entry's length word
before it copies the entry (lean-x86); the mapped entry passes that check. -/
theorem vector_packet (k : KernelData) (sp : AddressSpace) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (vector : BitVec 64) (n : BitVec 32) (writing : Bool)
    (selected : k.currentSpace? = some sp) (oneOrTwo : n.toNat = 1 ∨ n.toNat = 2)
    (arrayRange : AddressSpace.isUserRange vector.toNat (Iovec.size*n.toNat) = true)
    (firstRange : AddressSpace.isUserRange vector.toNat 16 = true)
    (mapped : sp.accessiblePrefix k.backing .read vector.toNat 16 = 16)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (Syscalls.Pipe.vector file opened id vector n writing).run ⟨k,[.error Errno.EFAULT],[],growths,cpu⟩ =
      .ok (.returns Errno.EFAULT.result, ⟨k,[],[],growths,cpu⟩) := by
  let ctx : Context := ⟨k,[.error Errno.EFAULT],[],growths,cpu⟩
  have read := LinuxUserProofs.VM.checkUserAccess_run (growths := growths) (cpu := cpu) k sp
    .read vector.toNat 16 [.error Errno.EFAULT] selected mapped
  have space : getAddressSpace.run ctx = .ok (sp,ctx) := by
    simp [getAddressSpace, StateT.run_bind, ctx, selected]; rfl
  have ok_bind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
  have bytes : ∃ bs, sp.readBytes k.backing vector.toNat 16 = some bs := by
    simp [AddressSpace.readBytes, mapped, guard]
  obtain ⟨bs, data⟩ := bytes
  have fault : (readUserBytes vector Iovec.size).run ctx =
      .ok (none, ⟨k,[],[],growths,cpu⟩) := by
    simp [readUserBytes, Iovec.size, StateT.run_bind, ctx, read, space, firstRange, data, ok_bind]
    rfl
  have lengthMapped : sp.accessiblePrefix k.backing .read (vector.toNat + Iovec.lengthOffset) wordSize =
      wordSize := full_slice mapped (by omega) (by simp only [Iovec.lengthOffset, wordSize]; omega)
  have lengthAccess := LinuxUserProofs.VM.checkUserAccess_run (growths := growths) (cpu := cpu) k sp
    .read (vector.toNat + Iovec.lengthOffset) wordSize [.error Errno.EFAULT] selected lengthMapped
  have lengthBytes : (sp.readBytes k.backing (vector.toNat + Iovec.lengthOffset) wordSize).isSome := by
    simp [AddressSpace.readBytes, lengthMapped, guard]
  apply (vector_import writing).2.1
  have first : AddressSpace.isUserRange vector.toNat Iovec.size = true := firstRange
  rcases oneOrTwo with h | h <;>
    simp [importUserIovecs, h, maxIovCount, fastIovCount, IovecAllocationChoice.read,
      copyIovecs, copyIovecs.loop, first, h ▸ arrayRange, StateT.run_bind, ok_bind, fault, ctx,
      lengthAccess, space, lengthBytes]
    <;> rfl

/-- The normal scalar write packet has no answers. Model memory supplies the actual
bytes gathered and the resulting pipe, for all positive charged requests up to PIPE_BUF. -/
theorem scalar_packet (k : KernelData) (sp : AddressSpace) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (q : LinuxUser.Pipe) (addr count : BitVec 64)
    (selected : k.currentSpace? = some sp) (found : k.pipe? id = some q)
    (reader : k.pipeHasReader id = true) (packed : Packed q)
    (direct : opened.hasFlag OpenFlags.O_DIRECT = false)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    let n := min count.toNat maxRwCount
    0 < n → n ≤ LinuxUser.Pipe.pageSize → queued q+n ≤ outMax →
    ReadableSegment k sp ⟨addr.toNat,n⟩ →
    ∃ bytes, bytes.length = n ∧ (Syscalls.Pipe.write file opened id addr count).run
      ⟨k,[],[],growths,cpu⟩ = .ok (.returns (BitVec.ofNat 64 n),
        published ⟨k,[],[],growths,cpu⟩ id (putBytes q bytes)) := by
  intro n pos small budget mapped
  obtain ⟨bytes, packet⟩ := gather_one k sp ⟨addr.toNat,n⟩ selected mapped (Nat.ne_of_gt pos) growths cpu
  have copied := packet [] none
  have size := gather_length _ _ _ _ copied
  exact ⟨_, size, sink_write _ _ _ found reader packed direct _ _ _ rfl size pos small budget copied⟩

end ProvableZdr.Llama2c.Pipe
