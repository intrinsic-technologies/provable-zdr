import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.FilePair
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers
import LinuxUserProofs.Process.PipePrefix
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.FilePair

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

private theorem consumeBuffers {left right : List LinuxUser.Pipe.Buffer}
    (same : left.map LinuxUser.Pipe.Buffer.bytes = right.map LinuxUser.Pipe.Buffer.bytes) (count : Nat) :
    (LinuxUser.Pipe.consume.go left count).map LinuxUser.Pipe.Buffer.bytes = (LinuxUser.Pipe.consume.go right count).map LinuxUser.Pipe.Buffer.bytes := by
  induction left generalizing right count with
  | nil => cases right <;> simp_all [LinuxUser.Pipe.consume.go]
  | cons x xs ih =>
    cases right with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨bytes, tail⟩ := List.cons.inj same
      simp only [LinuxUser.Pipe.consume.go, bytes]
      split
      · exact ih tail _
      · simp only [List.map_cons, tail]

private theorem consumedLength {left right : List LinuxUser.Pipe.Buffer}
    (same : left.map LinuxUser.Pipe.Buffer.bytes = right.map LinuxUser.Pipe.Buffer.bytes) (request copied : Nat) :
    LinuxUser.Pipe.consumedLength.go left request copied = LinuxUser.Pipe.consumedLength.go right request copied := by
  induction left generalizing right request copied with
  | nil => cases right <;> simp_all [LinuxUser.Pipe.consumedLength.go]
  | cons x xs ih =>
    cases right with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨bytes, tail⟩ := List.cons.inj same
      simp only [LinuxUser.Pipe.consumedLength.go, bytes]
      split
      · rfl
      · rw [ih tail]

/-- A read with the same request and copied byte count removes the same amount
from both pipes when their buffer byte lists agree. The unread buffer byte lists
still agree, even if the pipes have different inode metadata or buffer offsets. -/
theorem pipe_read_consumption {left right : LinuxUser.Pipe}
    (same : left.buffers.map LinuxUser.Pipe.Buffer.bytes = right.buffers.map LinuxUser.Pipe.Buffer.bytes) (request copied : Nat) :
    left.consumedLength request copied = right.consumedLength request copied ∧
      (left.consume (left.consumedLength request copied)).buffers.map LinuxUser.Pipe.Buffer.bytes =
        (right.consume (right.consumedLength request copied)).buffers.map LinuxUser.Pipe.Buffer.bytes := by
  have used : left.consumedLength request copied = right.consumedLength request copied :=
    consumedLength same request copied
  refine ⟨used, ?_⟩
  rw [used]
  exact consumeBuffers same _

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- Resolve a readable descriptor and follow the scalar user-range check to the
pipe read handler. -/
theorem scalar_read_pipe (ctx : Context) {table : FileTable} {space : AddressSpace}
    (d : DescriptorContext ctx.kernel table) (args : Read.Arguments) {id : PipeId}
    (fd : args.descriptor.toNat = d.descriptor) (files : ctx.kernel.currentFileTable? = some table)
    (mapped : ctx.kernel.currentSpace? = some space) (pipe : d.openFile.target = .pipe id)
    (readable : d.openFile.Readable) (range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true) :
    (Read.execute args).run ctx = (Syscalls.Pipe.read d.entry.openFileId d.openFile id args.buffer args.count).run ctx := by
  have tables : getFileTable.run ctx = .ok (table, ctx) := by
    simp [getFileTable, StateT.run_bind, files]
    rfl
  have spaces : getAddressSpace.run ctx = .ok (space, ctx) := by
    simp [getAddressSpace, StateT.run_bind, mapped]
    rfl
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d, ctx) := by
    cases d with
    | mk index entry opened atFd atFile =>
      exact descriptorContext_run _ _ index entry opened ctx atFd atFile
  have permitted : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
      .ok (.ok ⟨⟨readable⟩, range⟩, ctx) := by
    simp [checkRead, OpenFile.readable?, readable, transferSupport, pipe, range]
    rfl
  simp only [Read.execute, StateT.run_bind, StateT.run_get, pure_bind, tables, ok_bind, spaces,
    fd, lookup, permitted, FileOperations.read]
  split <;> rename_i target <;> rw [pipe] at target <;> cases target <;> rfl

/-- A zero-length scalar read finishes before looking up the pipe. -/
theorem scalar_read_pipe_zero (k : KernelData) {table : FileTable} {space : AddressSpace}
    (d : DescriptorContext k table) (raw : RawArguments) {id : PipeId}
    (fd : (raw.arg1.setWidth 32).toNat = d.descriptor) (files : k.currentFileTable? = some table)
    (mapped : k.currentSpace? = some space) (pipe : d.openFile.target = .pipe id)
    (readable : d.openFile.Readable) (range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (zero : raw.arg3 = 0) (noKvm : NoKvm k) (task : k.currentTask?.isSome = true)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k Read.number raw answers cpu =
      if answers = [] then .ok ⟨.returns 0, k, []⟩ else .error (.input .extra) := by
  let ctx : Context := ⟨k, answers, [], some [], cpu⟩
  have ran : (Read.execute (Read.Arguments.decode raw)).run ctx = .ok (.returns 0, ctx) := by
    rw [scalar_read_pipe ctx d (Read.Arguments.decode raw) fd files mapped pipe readable range]
    change (Syscalls.Pipe.read d.entry.openFileId d.openFile id raw.arg2 raw.arg3).run ctx = _
    rw [zero] <;> rfl
  exact runOutcome_release_rest k k answers answers _ _
    (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ ctx _ ran) noKvm.allKvmReferenced task

/-- A scalar read from a drained, writerless pipe returns EOF without consuming
answers or changing any kernel field. -/
theorem scalar_read_pipe_eof (k : KernelData) {table : FileTable} {space : AddressSpace}
    (d : DescriptorContext k table) (raw : RawArguments) {id : PipeId} {queue : LinuxUser.Pipe}
    (fd : (raw.arg1.setWidth 32).toNat = d.descriptor) (files : k.currentFileTable? = some table)
    (mapped : k.currentSpace? = some space) (pipe : d.openFile.target = .pipe id)
    (readable : d.openFile.Readable) (range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (found : k.pipe? id = some queue) (empty : queue.isEmpty = true) (closed : k.pipeHasWriter id = false)
    (noKvm : NoKvm k) (task : k.currentTask?.isSome = true) (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k Read.number raw answers cpu =
      if answers = [] then .ok ⟨.returns 0, k, []⟩ else .error (.input .extra) := by
  let ctx : Context := ⟨k, answers, [], some [], cpu⟩
  have ran : (Read.execute (Read.Arguments.decode raw)).run ctx = .ok (.returns 0, ctx) := by
    rw [scalar_read_pipe ctx d (Read.Arguments.decode raw) fd files mapped pipe readable range]
    exact pipeRead_eof ctx _ _ found empty closed _ _
  exact runOutcome_release_rest k k answers answers _ _
    (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ ctx _ ran) noKvm.allKvmReferenced task

/-- The VFS user-range check rejects an invalid scalar destination before
it inspects the pipe or consumes any answer. -/
theorem scalar_read_pipe_bad_range (k : KernelData) {table : FileTable} {space : AddressSpace}
    (d : DescriptorContext k table) (raw : RawArguments) {id : PipeId}
    (fd : (raw.arg1.setWidth 32).toNat = d.descriptor) (files : k.currentFileTable? = some table)
    (mapped : k.currentSpace? = some space) (pipe : d.openFile.target = .pipe id)
    (readable : d.openFile.Readable) (range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = false)
    (noKvm : NoKvm k) (task : k.currentTask?.isSome = true) (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k Read.number raw answers cpu =
      if answers = [] then .ok ⟨.returns Errno.EFAULT.result, k, []⟩ else .error (.input .extra) := by
  let ctx : Context := ⟨k, answers, [], some [], cpu⟩
  let args := Read.Arguments.decode raw
  have denied : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
      .ok (.error Errno.EFAULT.result, ctx) := by
    simp [checkRead, OpenFile.readable?, readable, transferSupport, pipe,
      show AddressSpace.isUserRange args.buffer.toNat args.count.toNat = false from range]
    rfl
  have ran : (Read.execute args).run ctx = .ok (.returns Errno.EFAULT.result, ctx) := by
    have tables : getFileTable.run ctx = .ok (table, ctx) := by
      simp [getFileTable, StateT.run_bind, ctx, files]
      rfl
    have spaces : getAddressSpace.run ctx = .ok (space, ctx) := by
      simp [getAddressSpace, StateT.run_bind, ctx, mapped]
      rfl
    have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d, ctx) := by
      cases d with
      | mk index entry opened atFd atFile =>
        exact descriptorContext_run _ _ index entry opened ctx atFd atFile
    simp only [Read.execute, StateT.run_bind, StateT.run_get, pure_bind, tables, ok_bind, spaces,
      show args.descriptor.toNat = d.descriptor from fd, lookup, denied] <;> rfl
  exact runOutcome_release_rest k k answers answers _ _
    (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ ctx _ ran) noKvm.allKvmReferenced task


end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
