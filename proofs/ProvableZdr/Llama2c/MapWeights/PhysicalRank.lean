import ProvableZdr.Llama2c.MapWeights.MapperWrites
import ProvableZdr.Llama2c.MapWeights.RankedSites
import ProvableZdr.Llama2c.MapWeights.MapperObserve
import ProvableZdr.Llama2c.MapWeights.FaultResources
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AllocatorWrites
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth Interior Img

private theorem noPipeInUser {l : Launch} {s : KernelState}
    (user : ∃ t, s.external.task? l.tid = some t ∧ t.phase = .user) :
    ∀ e, ¬PendingPipe l s e := by
  rintro e ⟨_,⟨task,found,phase⟩,_⟩
  obtain ⟨_,same,rfl'⟩ := user
  cases Option.some.inj (same.symm.trans found)
  rw [rfl'] at phase
  contradiction

theorem RankCursor.noPendingPipe {l R t q x} (h : RankCursor l R t q x) (e : SyscallEntry) :
    ¬PendingPipe l x.machine e := by
  obtain ⟨_,running,_⟩ := h.running
  exact noPipeInUser running.user e

theorem FaultExit.stageNoPendingPipe {l s n} (h : FaultExit.stageLive l s n) (e : SyscallEntry) :
    ¬PendingPipe l s e := by
  obtain ⟨x,_,_,_,_,_,rfl,_,_,killed,_⟩ := h
  obtain ⟨_,found,phase,_⟩ := killed.staged.kernel.task
  rintro ⟨_,⟨task,hit,syscall⟩,_⟩
  cases Option.some.inj (found.symm.trans hit)
  rw [phase] at syscall
  contradiction

/-- Physical inputs to the next native mapper or malloc instruction. -/
structure MapperPhysical (l : Launch) (s : KernelState) : Prop where
  memory : Calls.AllocatorReplies.PhysicalFacts l s
  fault : FaultFrame l s.external
  zombies : NoExternalZombie s.external
  only : OnlyTask s l.tid
  fsContext : ∃ ctx, s.external.currentFsContext? = some ctx
  idsMapped : s.external.hostFacts.fileIdentitiesMapped = .known true
  noPendingPipe : ∀ e, ¬PendingPipe l s e

theorem MapperPhysical.request {l s e} (h : MapperPhysical l s) (pending : PendingPipe l s e) :
    PipeQuiet s ∧ Nonempty (PipeRequest l s e) :=
  (h.noPendingPipe e pending).elim

abbrev MapperPhysical.atPrefix (l : Launch) (_q : List Decision) (x : State image) : Prop :=
  MapperPhysical l x.machine

theorem MapperPhysical.atCut {l c q H} (cut : CutState l c q H) (here : Here carry l c (Concrete.atPrefix l q)) :
    MapperPhysical l (Concrete.atPrefix l q) := by
  obtain ⟨_,_,staged,_,_⟩ := cut.kernel.staged
  exact ⟨Calls.AllocatorReplies.PhysicalFacts.entry here.1.2.2 here.2.2.1 cut.kernel.toKernelStore here.1.1.current,
    ⟨cut.kernel.quiet,cut.kernel.taskProcess,cut.kernel.socketAbsent,cut.kernel.armedBound⟩,
    staged.zombies,carry.onlyTask here.2.1,cut.kernel.fsContext,cut.kernel.idsMapped,noPipeInUser here.1.1.user⟩

/-- A successful native instruction changes only existing backing pages. Its
    certified write forms preserve the bytes of file-backed pages. -/
private theorem nativeMemory {l x y t u} (src : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (rules : BodyKeeps t.cursor.body) (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ag' : Agrees instrs.lifting y) (run' : Running y l.tid u) (inst : t.step image = .next u) :
    Calls.AllocatorReplies.PhysicalFacts l y.machine := by
  have from_ := (running_relation ag run).store
  have to_ := (running_relation ag' run').store
  have files : Files x.machine.external t.cursor.store := by
    rw [from_]
    exact ⟨src.apart,rfl,fun _ _ _ _ => rfl⟩
  have kept := rules.next files inst
  have store := thread_step_store inst
  have pages := threadNextPage inst
  rw [from_,to_] at store pages
  rw [to_] at kept
  have space : Memory.space y.machine.external = Memory.space x.machine.external := by rw [store]; rfl
  apply src.backing store kept.2 _ kept.1
  exact ⟨fun p hp => pages ▸ src.space.allocated.files p (kept.2.1 ▸ hp),
    fun a p off found => pages ▸ src.space.allocated.mapped a p off (space ▸ found)⟩

theorem MapperPhysical.afterTrigger {l : Launch} {x y : State image} {file answers}
    (h : MapperPhysical l x.machine) (ag : Agrees instrs.lifting x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    MapperPhysical l y.machine := by
  rcases ag.trigger_every file answers with rej | ⟨_,st,dl,tm,found,kind,armed,moved,_⟩
  · rw [rej] at go; contradiction
  rw [go] at moved
  cases moved
  have resources := openResourcesAfterExpiries
    ((TimersExpired.refl _).appendExpiry tm found kind armed)
  obtain ⟨ctx, hctx⟩ := h.fsContext
  exact ⟨⟨safeAfterExpiry dl tm h.memory.safe found kind,pipeFrameAfterExpiry dl tm h.memory.pipe found kind,
      ⟨h.memory.space.regions,h.memory.space.ordered,⟨h.memory.space.allocated.files,h.memory.space.allocated.mapped⟩⟩,h.memory.apart⟩,
    h.fault.timers ((TimersExpired.refl _).appendExpiry tm found kind armed),
    h.zombies.expiredKernel file st dl tm,onlyTask_expiredKernel h.only file st dl tm,
    ⟨ctx,resources.2.1.trans hctx⟩,resources.2.2.2.trans h.idsMapped,h.noPendingPipe⟩

theorem MapperPhysical.rankFrame (l : Launch) : RankFrame l (MapperPhysical.atPrefix l) where
  safe h := h.memory.safe
  observe _ ag run fn _ _ := mapperRunObserved ag run fn _
  network h id ev := engine_network_absent id ev (h.fault.sockets id)
  reap h pid := engine_reap_noExternalZombie pid h.zombies
  kept := by
    intro q x t u y d h _ ag run fn inst go
    rcases ag.lone_running instrs run h.only inst d with rej | ⟨rfl,scheduled⟩ |
      ⟨i,z,rfl,fired,runs,agrees,only,_⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨_,rfl,never⟩
    · rw [rej] at go; contradiction
    · rw [go] at scheduled; cases scheduled; exact h
    · rw [go] at fired; cases fired
      have store := thread_step_store inst
      rw [(running_relation ag run).store,(running_relation agrees runs).store] at store
      have tasks := congrArg KernelData.tasks store
      have sockets := congrArg KernelData.sockets store
      have processes := congrArg KernelData.processes store
      have count : armedCount y.machine.external = armedCount x.machine.external := by rw [store]; rfl
      have context := congrArg KernelData.currentFsContext? store
      have mapped := congrArg (fun k : KernelData => k.hostFacts.fileIdentitiesMapped) store
      obtain ⟨ctx,found⟩ := h.fsContext
      exact ⟨nativeMemory h.memory (mapperCursorWrites (running_relation ag run).boundary fn) ag run agrees runs inst,
        h.fault.ofFields tasks sockets (Nat.le_of_eq count),h.zombies.of_processes processes,only,
        ⟨ctx,context.trans found⟩,mapped.trans h.idsMapped,noPipeInUser runs.user⟩
    · exact h.afterTrigger ag go
    · rw [vm_reject (engine_reap_noExternalZombie pid h.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id e (h.fault.sockets id))] at go; contradiction
    · exact (never _ _ go).elim

/-- Restore the physical caller after the actual matching RET. The allocator's
    tight post transports the process and timer fields from its entry. -/
theorem MapperPhysical.heapReturn {l entry start stack q x y u v o c J depth size}
    (source : MapperPhysical l start.machine) (walk : Walked l entry start stack)
    (reach : MallocReach.certificate.InteriorPC l entry start stack)
    (path : AllocatorInterior l instrs entry start stack q x)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (ret : ReturnThread image stack o u)
    (pop : Thread.ret image stack o = .next v) (agree : Agrees instrs.lifting y)
    (back : Running y l.tid v) (only : OnlyTask y.machine l.tid)
    (post : HeapPost c o J depth size) (input : c.call.mem = start.machine.external)
    (output : o.store = y.machine.external) : MapperPhysical l y.machine := by
  have memory := Calls.AllocatorReplies.interiorFacts WriteForms.mallocWrites walk (fun h => (reach h).1) source.memory path
  have body := WriteForms.mallocWrites.cursor (running_relation ag run).boundary ((reach path).1.running run).fn
  have kept : KernelKept start.machine.external y.machine.external := input ▸ output ▸ post.frame.kernel
  have process := KernelKept.field_eq KernelData.processes (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) kept
  have fsc : y.machine.external.currentFsContext? = start.machine.external.currentFsContext? := by
    obtain ⟨task,phase,old,now⟩ := kept.currentTask
    have contexts := KernelKept.field_eq KernelData.fsContexts (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) kept
    unfold KernelData.currentFsContext? KernelData.fsContext?
    rw [old,now,contexts]
    rfl
  have ids := KernelKept.field_eq (fun k => k.hostFacts.fileIdentitiesMapped)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) kept
  obtain ⟨ctx, fctx⟩ := source.fsContext
  exact ⟨nativeMemory memory body ag run agree back (ret.step.trans pop),source.fault.heap kept,
    source.zombies.of_processes process,only,⟨ctx,fsc.trans fctx⟩,ids.trans source.idsMapped,noPipeInUser back.user⟩

end ProvableZdr.Llama2c.MapWeights
