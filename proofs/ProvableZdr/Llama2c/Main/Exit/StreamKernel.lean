import ProvableZdr.Llama2c.Main.Exit.Travel
import ProvableZdr.Llama2c.Main.Cleanup.StdinReply

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition

/-- Kernel facts needed by the FILE callbacks before the stdout flush. The
    length records exactly the bytes already charged to the sink at the cut. -/
structure StreamKernel (l : Launch) (used : Nat) (s : KernelState) : Prop where
  pipes : PipeFrame l s
  quiet : PipeQuiet s
  noHandler : ∀ a, ¬ HandlerAt s.external l.tid a
  sink : (pipeBytes s l.ports.sink).length = used
  space : ∃ sp, s.external.currentSpace? = some sp
  allocated : ∀ x p off, Memory.location (Memory.space s.external) x = some (p,off) → p < s.external.backing.nextPage

theorem streamAtCut {l : Launch} {s : KernelState} (h : Here Concrete.carry l .exit s) :
    StreamKernel l (pipeBytes s l.ports.sink).length s := by
  obtain ⟨_,_,_,rfl,cut⟩ := h.2.1
  obtain ⟨sp,selected,_⟩ := cut.kernel.space
  exact ⟨cut.files.endpoints,⟨cut.kernel.quiet,cut.kernel.noKvm⟩,cut.kernel.noHandler l.tid,rfl,⟨sp,selected⟩,cut.kernel.allocatedMappings⟩

private theorem backingFrame {l : Launch} {s t : KernelState} (frame : PipeFrame l s) {back}
    (eq : t.external = { s.external with backing := back }) : PipeFrame l t := by
  constructor
  · unfold descriptorFile?; rw [eq]; exact frame.stdin
  · unfold descriptorFile?; rw [eq]; exact frame.stdout
  · unfold descriptorFile?; rw [eq]; exact frame.stderr
  · intro fd member; unfold descriptionId?; rw [eq]; exact frame.identities fd member
  · rw [eq]; exact frame.source
  · rw [eq]; exact frame.closed
  · rw [eq]; exact frame.sink
  · rw [eq]; exact frame.reader

theorem StreamKernel.after {l used s t} (old : StreamKernel l used s)
    (store : NativeStore s.external t.external) : StreamKernel l used t := by
  have backing {k k' : KernelData} (h : NativeStore k k') : ∃ back, k' = { k with backing := back } := by
    induction h with
    | same => exact ⟨_,rfl⟩
    | write ptr value _ => exact (KeptBytes.store _ ptr value).eq
    | trans _ _ left right =>
      obtain ⟨a,ha⟩ := left
      obtain ⟨b,hb⟩ := right
      exact ⟨b,by rw [hb,ha]⟩
  have pages {k k' : KernelData} (h : NativeStore k k') : k'.backing.nextPage = k.backing.nextPage := by
    induction h with
    | same => rfl
    | write => exact nextPage_memStore ..
    | trans _ _ left right => exact right.trans left
  have count := pages store
  obtain ⟨back,same⟩ := backing store
  refine ⟨backingFrame old.pipes same,?_,?_,?_,?_,?_⟩
  · unfold PipeQuiet; rw [same]; exact ⟨old.quiet.1.of_tasks rfl,⟨old.quiet.2.files,old.quiet.2.vms⟩⟩
  · rw [same]; exact old.noHandler
  · unfold pipeBytes; rw [same]; exact old.sink
  · rw [same]; exact old.space
  · rw [count,same]; exact old.allocated

theorem StreamKernel.expired {l used s file timer st} (h : StreamKernel l used s) (dl tm)
    (found : s.external.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd st) :
    StreamKernel l used {s with external := expiredKernel s.external file st dl tm} :=
  ⟨BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.pipes found target,
    ⟨quiet_expiredKernel h.quiet.1 file st dl tm,noKvm_expiredKernel h.quiet.2 file st dl tm⟩,h.noHandler,h.sink,h.space,h.allocated⟩

theorem StreamKernel.phase {l used s t} (old : StreamKernel l used s) (ch : PhaseChanged s.external t.external l.tid) (cur : s.external.current = some l.tid) :
    StreamKernel l used t := by
  have mem := ch.memory cur
  have changed := ch
  obtain ⟨task,mode,was,_,_,eq⟩ := changed
  have now : t.external.task? l.tid = some {task with phase := mode} := by rw [eq]; simp [task?_setTask]
  have fds (fd) : descriptorFile? t l.tid fd = descriptorFile? s l.tid fd := by
    unfold descriptorFile?; rw [now,was,eq]; rfl
  have ids (fd) : descriptionId? t l.tid fd = descriptionId? s l.tid fd := by
    unfold descriptionId?; rw [now,was,eq]; rfl
  refine ⟨⟨(fds 0).trans old.pipes.stdin,(fds 1).trans old.pipes.stdout,(fds 2).trans old.pipes.stderr,
    fun fd h => (ids fd).trans (old.pipes.identities fd h),?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [eq]; exact old.pipes.source
  · rw [eq]; exact old.pipes.closed
  · rw [eq]; exact old.pipes.sink
  · rw [eq]; exact old.pipes.reader
  · exact ⟨ch.quiet old.quiet.1,ch.noKvm old.quiet.2⟩
  · intro a hit; exact old.noHandler a (ch.handlerAt.mp hit)
  · unfold pipeBytes; rw [eq]; exact old.sink
  · rw [mem.1]; exact old.space
  · have hspace : Memory.space t.external = Memory.space s.external := congrArg (·.getD {}) mem.1
    rw [hspace,mem.2]; exact old.allocated

end ProvableZdr.Llama2c.Main.Exit
