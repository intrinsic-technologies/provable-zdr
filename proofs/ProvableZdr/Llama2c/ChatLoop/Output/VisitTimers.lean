import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Callback
import ProvableZdr.Llama2c.MapWeights.TimerFrame

namespace ProvableZdr.Llama2c.ChatLoop.Output
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng
open ProvableZdr.Llama2c.MapWeights

/-- Timer history since the current syscall boundary, plus quietness of the currently reachable
    descriptions. Unrelated descriptions may expire between output calls. -/
structure VisitTimers (initial now : KernelData) : Prop where
  history : TimerFrame initial now
  quiet : TableQuiet now

theorem VisitTimers.atChat {l ds H} (cut : CutState l .chat ds H)
    (atChat : At l .chat (atPrefix l ds)) :
    VisitTimers (atPrefix l ds).external (atPrefix l ds).external :=
  ⟨.refl _,TableQuiet.of_reachable atChat.1.current cut.kernel.timers⟩

theorem VisitTimers.afterHeap {initial m n} (atEntry : VisitTimers initial m) (frame : KernelKept m n) :
    VisitTimers initial n := by
  have elapsed := TimerFrame.of_heap frame
  exact ⟨atEntry.history.trans elapsed,elapsed.tableQuiet frame.currentFileTable atEntry.quiet⟩

theorem VisitTimers.afterWrites {initial m n W} (before : VisitTimers initial m)
    (writes : KeptBytes m n W) : VisitTimers initial n := by
  obtain ⟨_,eq⟩ := writes.eq
  rw [eq]
  exact ⟨before.history,before.quiet⟩

theorem VisitTimers.afterExpiry {initial m n} (before : VisitTimers initial m) (expired : TimersExpired m n) :
    VisitTimers initial n := by
  have elapsed : TimerFrame m n := expired.mapKernel (fun k => {m with openFiles := k.openFiles, time := k.time})
    (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm,rfl⟩)
  have tables : n.currentFileTable? = m.currentFileTable? := by
    clear before elapsed
    induction expired with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  exact ⟨before.history.trans elapsed,elapsed.tableQuiet tables before.quiet⟩

/-- A writev wakeup can update epolls. Every armed timer description keeps
    its own descriptor identity, so the next expiry interval starts quiet. -/
theorem VisitTimers.afterPipeWrite {initial m n id bytes raw} (before : VisitTimers initial m)
    (effect : Musl.Stdio.PipeWrite.Effect m id bytes raw n) : VisitTimers n n := by
  refine ⟨.refl _,?_⟩
  have wake (q : LinuxUser.Pipe) : TableQuiet (Pipe.afterWrite m id q) := by
    intro tab selected fd entry member
    have old := before.quiet tab selected fd entry member
    change (armedTimers {m with openFiles := m.openFiles.mapEpolls _})[entry.openFileId]? = none
    rw [←old]
    simp only [armedTimers, OpenFileTable.mapEpolls, Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_map]
    cases found : m.openFiles.openFiles[entry.openFileId]? with
    | none => rfl
    | some f => cases tag : f.target <;> simp [tag,Option.filter,isArmed,OpenTarget.testEpoll]
  cases effect <;> first | exact before.quiet | exact wake _

theorem VisitTimers.afterPhase {initial m n tid} (before : VisitTimers initial m)
    (phase : PhaseChanged m n tid) (current : m.current = some tid) : VisitTimers initial n := by
  obtain ⟨task,p,found,_,_,rfl⟩ := phase
  have table : (m.setTask tid {task with phase := p}).currentFileTable? = m.currentFileTable? := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,current,task?_setTask,found,KernelData.fileTable?]
    rfl
  exact ⟨before.history,fun tab sel fd entry member => before.quiet tab (table ▸ sel) fd entry member⟩

/-- The native writev callback covers expired timers before the syscall,
    epoll wakeups in the raw result, and FILE/errno writes after resumption. -/
theorem VisitTimers.writerReturn {initial c fd id tid pending raw kernel resumed v out}
    (timers : VisitTimers initial c.mem)
    (post : Musl.Stdio.PipeWrite.Post c fd id tid pending raw kernel resumed v out) :
    VisitTimers initial pending.external ∧ VisitTimers kernel out.store := by
  obtain ⟨prior,expired,phase⟩ := post.entered
  have atSyscall := ((timers.afterWrites (Musl.Stdio.WriteRequest.frame c)).afterExpiry expired).afterPhase phase
    (phase.current.symm.trans post.current)
  have atReply := (atSyscall.afterPipeWrite post.effect).afterPhase post.phase
    (post.effect.memory.1.trans post.current)
  exact ⟨atSyscall,atReply.afterWrites post.returned.frame⟩

end ProvableZdr.Llama2c.ChatLoop.Output
