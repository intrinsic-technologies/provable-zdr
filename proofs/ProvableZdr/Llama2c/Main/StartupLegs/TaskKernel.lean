import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Main.Startup.KernelLookup

/-! # Kernel facts across the two TLS task updates

`set_thread_area`/`arch_prctl` and `set_tid_address` change only the current task: its phase,
or its clear-child-TID address. `KernelFacts.setTask` carries the kernel facts across any update
of the current task that keeps its process, space, file table, filesystem context, robust list,
signal mask and quiet fields (`SameTask`). `KernelFacts.phase` and `KernelFacts.clearTid` are
the two specializations. -/

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c Mallocng

/-- What an update of the current task keeps, for the kernel facts. -/
structure SameTask (task next : Task) : Prop where
  process : next.process = task.process
  space : next.space = task.space
  fileTable : next.fileTable = task.fileTable
  fsContext : next.fsContext = task.fsContext
  robust : next.robustHead = task.robustHead
  blocked : next.blockedSignals = task.blockedSignals
  filters : next.seccompFilters = task.seccompFilters
  signals : next.signalPending = task.signalPending
  rseq : next.rseq = task.rseq
  notify : next.rseqNotify = task.rseqNotify

private theorem factsSetTask {l : Launch} {s : KernelState} {task next : Task} (h : KernelFacts l s)
    (cur : s.external.current = some l.tid) (found : s.external.task? l.tid = some task)
    (same : SameTask task next) : KernelFacts l { s with external := s.external.setTask l.tid next } := by
  have before : s.external.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  have after_ : (s.external.setTask l.tid next).currentTask? = some next := by
    simp [KernelData.currentTask?, cur, task?_setTask]
  have proc : (s.external.setTask l.tid next).currentProcess? = s.external.currentProcess? := by
    rw [KernelData.currentProcess?, after_, KernelData.currentProcess?, before]
    change (s.external.setTask l.tid next).process? next.process = s.external.process? task.process
    rw [same.process]; rfl
  have look := (ProvableZdr.Llama2c.Main.Startup.KernelLookup.refl s.external).setTask cur found next same.space
    same.fileTable same.fsContext
  have spaceEq : LinuxUserProofs.Memory.space (s.external.setTask l.tid next) =
      LinuxUserProofs.Memory.space s.external := by
    unfold LinuxUserProofs.Memory.space; rw [look.selected]
  have tq := h.quiet l.tid task found
  obtain ⟨task₀, pr, a, g, f⟩ := h.staged
  have e := a.found
  rw [found] at e
  cases e
  refine ⟨⟨?_, ?_, ?_, ?_, h.allocatedFiles, ?_, ?_⟩, h.armedBound, ?_, ?_,
    CurrentDataLimit.of_currentProcess h.dataLimit proc, ?_, ?_, h.fileSystem, h.idsMapped,
    h.socketAbsent, ?_, ?_, ?_⟩
  · exact ⟨h.noKvm.files, h.noKvm.vms⟩
  · rintro t addr ⟨task', process, signal, ht, hp, rest⟩
    change (s.external.setTask l.tid next).task? t = some task' at ht
    rw [task?_setTask] at ht
    split at ht
    · rename_i same_t
      cases ht
      subst same_t
      exact h.noHandler _ addr ⟨task, process, signal, found, same.process ▸ hp, rest⟩
    · exact h.noHandler t addr ⟨task', process, signal, ht, hp, rest⟩
  · obtain ⟨sp, sel, pos, ord⟩ := h.space
    exact ⟨sp, look.selected.trans sel, pos, ord⟩
  · obtain ⟨p, hp⟩ := h.process
    exact ⟨p, proc.trans hp⟩
  · intro x p off loc
    change LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space (s.external.setTask l.tid next)) x =
      some (p, off) at loc
    rw [spaceEq] at loc
    exact h.allocatedMappings x p off loc
  · intro x mp p hit
    change (LinuxUserProofs.Memory.space (s.external.setTask l.tid next)).mappingAt? x = some mp at hit
    rw [spaceEq] at hit
    exact h.filesApart x mp p hit
  · intro fd file state deadline hfile target
    apply h.timers fd file state deadline _ target
    have t1 : (s.external.setTask l.tid next).task? l.tid = some next := by rw [task?_setTask]; simp
    simp only [LinuxUserPrelude.descriptorFile?, Option.bind_eq_bind, t1, Option.bind] at hfile
    simp only [LinuxUserPrelude.descriptorFile?, Option.bind_eq_bind, found, Option.bind]
    rw [same.fileTable] at hfile
    exact hfile
  · intro task' ht
    change (s.external.setTask l.tid next).task? l.tid = some task' at ht
    rw [task?_setTask, if_pos rfl] at ht
    cases ht
    rw [same.process]
    exact h.taskProcess task found
  · obtain ⟨p, lim, hp, hl⟩ := h.nofileLimit
    exact ⟨p, lim, proc.trans hp, hl⟩
  · obtain ⟨ctx, hc⟩ := h.fsContext
    exact ⟨ctx, look.cwd.trans hc⟩
  · refine ⟨next, pr, ⟨by change (s.external.setTask l.tid next).task? l.tid = some next; rw [task?_setTask]; simp,
      same.process ▸ a.group, toList_setTask_alone a.alone, same.robust ▸ a.robust, same.process ▸ a.outsideInit,
      a.children, a.modeled, a.external, a.notifying, a.zombies⟩, g, ?_⟩
    unfold Engine.forcedHandler at f ⊢
    rw [same.blocked]
    exact f
  · change LaunchState.LowPages (LinuxUserProofs.Memory.space (s.external.setTask l.tid next))
    rw [spaceEq]
    exact h.low
  · exact h.quiet.setTask l.tid ⟨same.filters ▸ tq.filters, same.signals ▸ tq.signals,
      same.rseq ▸ tq.registration, same.notify ▸ tq.notify⟩

/-- **Kernel facts across an update of the current task** that keeps what `SameTask` names. -/
theorem KernelFacts.setTask {l : Launch} {s z : KernelState} {task next : Task} (h : KernelFacts l s)
    (cur : s.external.current = some l.tid) (found : s.external.task? l.tid = some task)
    (same : SameTask task next) (eq : z.external = s.external.setTask l.tid next) : KernelFacts l z :=
  (factsSetTask h cur found same).of_store eq

/-- Kernel facts across a phase change of the current task. -/
theorem KernelFacts.phase {l : Launch} {s z : KernelState} (h : KernelFacts l s)
    (cur : s.external.current = some l.tid) (p : PhaseChanged s.external z.external l.tid) : KernelFacts l z := by
  obtain ⟨task, phase, found, _, _, eq⟩ := p
  exact KernelFacts.setTask (next := { task with phase }) h cur found ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ eq

/-- Kernel facts across `set_tid_address` on the current task. -/
theorem KernelFacts.clearTid {l : Launch} {s z : KernelState} {ptr : BitVec 64} (h : KernelFacts l s)
    (cur : s.external.current = some l.tid) (c : ClearChildTidSet s.external z.external l.tid ptr) :
    KernelFacts l z := by
  obtain ⟨task, found, eq⟩ := c
  exact KernelFacts.setTask (next := { task with clearChildTid := ptr }) h cur found ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ eq

end ProvableZdr.Llama2c.Composition.Concrete
