import ProvableZdr.Llama2c.ReadCheckpoint.OpenRequestRoom
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLookup
import ProvableZdr.Llama2c.Musl.Stdio.OpenKernel

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Composition

/-- The checkpoint carry supplies all file-lookup resources for the model path. -/
theorem checkpointEntryKernelRoom {l ds H s} (slot : CheckpointSlot l ds H s)
    (kernel : Concrete.KernelFacts l s) (pipes : PipeFrame l s)
    (current : s.external.current = some l.tid) :
    Nonempty (OpenEntry.KernelRoom s.external (reg s .rdi) false) := by
  obtain ⟨proc, lim, process, bound⟩ := kernel.nofileLimit
  obtain ⟨ctx, cwd⟩ := kernel.fsContext
  obtain ⟨table, descriptors, _⟩ := slot.freeFd
  obtain ⟨space, selected, _⟩ := kernel.space
  obtain ⟨task, _, staged, _⟩ := kernel.staged
  have active : s.external.currentTask? = some task := by
    simp [KernelData.currentTask?, current, staged.found]
  have path := checkpointPathWord slot kernel.toKernelStore
  have view : LinuxUserProofs.Memory.space s.external = space := by
    simp [LinuxUserProofs.Memory.space, selected]
  exact ⟨⟨task, proc, lim, space, table, ctx, active, process, bound, selected, descriptors,
    cwd, kernel.idsMapped, kernel.noKvm, view ▸ path, checkpointFdAvailable slot kernel pipes current⟩⟩

/-- The entry path and descriptor room survive all reader and fopen prologue stores. -/
theorem checkpointSpilledKernelRoom {l ds H s} (slot : CheckpointSlot l ds H s)
    (kernel : Concrete.KernelFacts l s) (pipes : PipeFrame l s)
    (current : s.external.current = some l.tid) (c : Call)
    (stack : c.rsp = reg s .rsp) (mem : c.mem = s.external)
    (arg : word c.args 7 = reg s .rdi) :
    Nonempty (OpenEntry.KernelRoom (Fopen.input (atFopen c)) (word c.args 7) false) := by
  obtain ⟨room⟩ := checkpointEntryKernelRoom slot kernel pipes current
  let top := (reg s .rsp + 24) + 968
  have addr : c.rsp = top - BitVec.ofNat 64 992 := by rw [stack]; dsimp [top]; bv_omega
  have w := slot.locals.heap.window
  have lower := w.lower (d := 992) (by decide)
  apply checkpointKernelRoom (above := 8)
  · rw [mem, addr]
    exact lower.shrink (by decide) (by decide)
  · simpa only [mem,arg] using room
  · rw [addr, w.at_ (k := 992) (by decide), arg]
    exact Nat.le_trans (Nat.sub_le _ _) slot.modelPath.2.2.2.2.1

/-- Lookup evidence used by the public timer-aware fopen precondition. -/
theorem checkpointFopenLookup {l : Launch} {k c v} (req : OpenEntry.Request c v)
    (env : OpenEntry.KernelRoom k (word c.args 7) false)
    (fs : k.fileSystem = l.initial.external.fileSystem) :
    OpenLookup.Ready k (callArguments v) ∧ OpenLookup.Release k (callArguments v) l.ports.model := by
  let a := callArguments v
  have path : OpenLookup.PathWord env.space k.backing a.arg1 false := by
    change OpenLookup.PathWord _ _ (callArguments v).arg1 false
    rw [req.path]; exact env.path
  have decoded : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, show a.arg2 = _ from req.flags, OpenLookup.readOnlyRequest]
  have rel : OpenLookup.Release k a l.ports.model := by
    intro task proc limit space table ctx _ _ _ selected _ _
    cases env.selected.symm.trans selected
    rw [decoded]
    exact checkpointOpenFacts (.atLaunch l) k fs env.mapped _ _ _ path
  obtain ⟨facts⟩ := rel _ _ _ _ _ _ env.current env.process env.descriptorLimit env.selected env.descriptors env.cwd
  -- The read-only open modifies nothing, so it reaches no ELF-interpreter gap.
  have readOnly : (Open.Arguments.decode a).toRequest.modifies = false := by
    rw [decoded]; change (OpenLookup.readOnlyRequest 0).modifies = false; decide +kernel
  have ready : OpenLookup.Ready k a := by
    refine ⟨_,_,_,_,_,_,env.current,env.process,env.descriptorLimit,env.selected,env.descriptors,env.cwd,?_,?_,?_,?_,OpenTruncateTargets.of_no_truncate facts.noTruncate,OpenInterpreterNoGap.of_readOnly readOnly⟩
    · rw [decoded]; exact OpenLookup.pathAccess env.selected path
    · intro reason; rw [facts.prepared]; intro h; cases h
    · intro p ok reason; cases facts.prepared.symm.trans ok; rw [facts.lookup]; intro h; cases h
    · intro p ok file m target reason; cases facts.prepared.symm.trans ok
      cases facts.lookup.symm.trans target; rw [facts.opened]; intro h; cases h
  exact ⟨ready, rel⟩

/-- At the reader's fopen syscall, every packet either rejects or produces the
    descriptor outcome for /m. At least one packet makes progress. -/
theorem checkpointOpenReplies {l : Launch} {k c v} (req : OpenEntry.Request c v)
    (env : OpenEntry.KernelRoom k (word c.args 7) false)
    (fs : k.fileSystem = l.initial.external.fileSystem) (cpu : CpuInfo) :
    (∀ answers, (∃ err, Syscalls.execute k (callNumber v) (callArguments v) answers cpu = .error (.input err)) ∨
      ∃ raw dst, OpenEntry.Returned k false l.ports.model l.ports.tokenizer raw dst ∧
        Syscalls.execute k (callNumber v) (callArguments v) answers cpu = .ok ⟨.returns raw,dst,[]⟩) ∧
    (∃ answers raw dst, OpenEntry.Returned k false l.ports.model l.ports.tokenizer raw dst ∧
      Syscalls.execute k (callNumber v) (callArguments v) answers cpu = .ok ⟨.returns raw,dst,[]⟩) := by
  obtain ⟨ready, rel⟩ := checkpointFopenLookup req env fs
  rw [req.number]
  constructor
  · intro answers
    rcases OpenLookup.every ready rel env.noKvm answers cpu with fail | ⟨raw,dst,post,ran⟩
    · exact .inl fail
    · exact .inr ⟨raw,dst,OpenLookup.descriptors (fd := 3) post env.available,ran⟩
  · obtain ⟨answers,raw,dst,post,ran⟩ := OpenLookup.someReply ready rel env.noKvm cpu
    exact ⟨answers,raw,dst,OpenLookup.descriptors (fd := 3) post env.available,ran⟩

end ProvableZdr.Llama2c.ReadCheckpoint
