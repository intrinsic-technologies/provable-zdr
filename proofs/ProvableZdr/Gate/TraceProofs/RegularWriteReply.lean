import ProvableZdr.Gate.TraceProofs.PipeWritePass
import ProvableZdr.Gate.TraceProofs.RegularRead
import LinuxUserProofs.VM.WriteFileReply
import LinuxUserProofs.VM.WriteEvery

/-! Replay an admitted `write(2)` reply on the child's pipe, regular file or tty. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- The returned kernel is the handler's, with only task records rewritten: the engine puts the
caller back in user phase. -/
def Returned (handler after : KernelData) : Prop := ∃ tasks, after = {handler with tasks := tasks}

/-- Complete an admitted returning call once both handlers are known. The observer sees the same
decision, events, registers and sink bytes on both machines. -/
theorem pair_returned_call {j s tid jt st e answers leftSink rightSink finish events value kj ks}
    (joint : StartupCall.Pending j tid jt e) (solo : StartupCall.Pending s tid st e)
    (run : Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok ⟨.returns value,kj,[]⟩)
    (guarded : Rseq.areasKept j.external kj = true)
    (stand : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok ⟨.returns value,ks,[]⟩)
    (soloAreas : Rseq.areasKept s.external ks = true)
    (jcur : kj.current = j.external.current) (jtasks : kj.tasks = j.external.tasks)
    (scur : ks.current = s.external.current) (stasks : ks.tasks = s.external.tasks)
    (before : Llama2c.pipeBytes j leftSink = Llama2c.pipeBytes s rightSink)
    (sink : Llama2c.pipeBytes {j with external := kj} leftSink =
      Llama2c.pipeBytes {s with external := ks} rightSink)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ next, Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep tid leftSink rightSink ⟨j,.reply answers,finish,events⟩ ⟨s,.reply answers,next,events⟩ ∧
      ThreadContext.capture finish = ThreadContext.capture next ∧
      Returned kj finish.external ∧ Returned ks next.external ∧
      finish = replyAfter j tid kj jt e value ∧ next = replyAfter s tid ks st e value := by
  let je : PendingEntry j tid jt e := ⟨joint.current,joint.found,joint.phase,joint.filters⟩
  let se : PendingEntry s tid st e := ⟨solo.current,solo.found,solo.phase,solo.filters⟩
  have normal := accepted_return_normal je run actual
  have retJ : ReturningReply j tid e answers kj jt e value [] := by
    refine ⟨run,jcur.trans joint.current,?_,joint.phase,joint.quiet,joint.refresh,guarded⟩
    simpa only [KernelData.task?,jtasks] using joint.found
  have retS : ReturningReply s tid e answers ks st e value [] := by
    refine ⟨stand,scur.trans solo.current,?_,solo.phase,solo.quiet,solo.refresh,soloAreas⟩
    simpa only [KernelData.task?,stasks] using solo.found
  obtain ⟨real,other,matched,regs⟩ := pair_returning_reply je se retJ retS normal before sink
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (actual.symm.trans real)
  exact ⟨_,other,matched,regs,⟨_,rfl⟩,⟨_,rfl⟩,rfl,rfl⟩

/-! ## The pipe target -/

private theorem lookup (ctx : Context) {table} (d : DescriptorContext ctx.kernel table) :
    (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d, ctx) := by
  cases d with
  | mk fd entry opened fdFound fileFound =>
    exact VM.descriptorContext_run _ _ fd entry opened ctx fdFound fileFound

/-- Follow the fd and the VFS checks from write's syscall handler to the pipe. -/
theorem write_pipe (ctx : Context) {table space} (d : DescriptorContext ctx.kernel table)
    (args : Write.Arguments) (fd : args.descriptor.toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table)
    (mapped : ctx.kernel.currentSpace? = some space) {id : PipeId}
    (pipe : d.openFile.target = .pipe id) (writable : d.openFile.Writable)
    (range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true) :
    (Write.execute args).run ctx =
      (Syscalls.Pipe.write d.entry.openFileId d.openFile id args.buffer args.count).run ctx := by
  have tables : getFileTable.run ctx = .ok (table, ctx) := by
    simp [getFileTable, StateT.run_bind, files]; rfl
  have spaces : getAddressSpace.run ctx = .ok (space, ctx) := by
    simp [getAddressSpace, StateT.run_bind, mapped]; rfl
  have permitted : (checkWrite "write" d args.buffer.toNat args.count.toNat).run ctx =
      .ok (.ok ⟨⟨writable⟩, range⟩, ctx) := by
    simp [checkWrite, OpenFile.writable?, writable, transferSupport, pipe, range]; rfl
  simp only [Write.execute, StateT.run_bind, StateT.run_get, pure_bind, tables, PipePass.ok_bind, spaces,
    fd, lookup, permitted, FileOperations.write]
  split <;> simp_all

/-- The answer-dependent transfer of a pipe `write`: `none` is the zero-length request, which
touches nothing. Otherwise the first pass's choice, with its byte count and queue. -/
abbrev PipeWriteChoice := Option PipePass.Choice

def PipeWriteChoice.kernel (k : KernelData) (id : PipeId) : PipeWriteChoice → KernelData
  | none => k
  | some c => c.kernel k id

theorem PipeWriteChoice.kept {k : KernelData} (no : NoKvm k) (id : PipeId) (c : PipeWriteChoice) :
    (c.kernel k id).current = k.current ∧ (c.kernel k id).tasks = k.tasks ∧
      (c.kernel k id).spaces = k.spaces ∧ (c.kernel k id).backing = k.backing ∧ NoKvm (c.kernel k id) := by
  cases c with
  | none => exact ⟨rfl, rfl, rfl, rfl, no⟩
  | some c => exact c.kept no id

/-! ## The regular-file target -/

/-! ## The tty target -/

/-! ## The site, the pair and the handler -/

end ProvableZdr.Gate.FrameProofs
