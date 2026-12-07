import ProvableZdr.Llama2c.Game.Cuts
import ProvableZdr.Llama2c.Musl.Stdio.Heap
import ProvableZdr.Llama2c.MapWeights.TimerFrame

namespace ProvableZdr.Llama2c.MapWeights
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition

/-- Resources needed by the staged default SIGSEGV tail on the reached store. -/
structure FaultFrame (l : Launch) (m : KernelData) : Prop where
  quiet : Quiet m
  process : ∀ task, m.task? l.tid = some task → task.process = l.tid.toProcessId
  sockets : ∀ id, m.socket? id = none
  armed : armedCount m ≤ armedCount l.initial.external

theorem FaultFrame.ofFields {l m n} (h : FaultFrame l m) (tasks : n.tasks=m.tasks)
    (sockets : n.sockets=m.sockets) (count : armedCount n ≤ armedCount m) : FaultFrame l n := by
  refine ⟨h.quiet.of_tasks (k' := n) tasks,?_,?_,Nat.le_trans count h.armed⟩
  · intro t found; apply h.process t; simpa only [KernelData.task?,tasks] using found
  · intro id; simpa only [KernelData.socket?,sockets] using h.sockets id

theorem FaultFrame.stores {l m n W} (h : FaultFrame l m) (writes : KeptBytes m n W) : FaultFrame l n := by
  obtain ⟨_,rfl⟩ := writes.eq
  exact h.ofFields rfl rfl (Nat.le_refl _)

theorem FaultFrame.timers {l m n} (h : FaultFrame l m) (elapsed : TimersExpired m n) : FaultFrame l n := by
  have rest := timers_rest elapsed
  have tasks := congrArg KernelData.tasks rest
  have sockets := congrArg KernelData.sockets rest
  have frame : TimerFrame m n := elapsed.mapKernel (fun x => {m with openFiles := x.openFiles, time := x.time})
    (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm,rfl⟩)
  exact h.ofFields tasks sockets frame.count

theorem FaultFrame.heap {l m n} (h : FaultFrame l m) (kept : KernelKept m n) : FaultFrame l n := by
  obtain ⟨tid,t,phase,current,found,tasks⟩ := kept.tasks
  have quiet := h.quiet.setTask tid ((h.quiet tid t found).withPhase phase)
  have sock := KernelKept.field_eq KernelData.sockets (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) kept
  refine ⟨quiet.of_tasks (k' := n) tasks,?_,fun id => by simpa only [KernelData.socket?,sock] using h.sockets id,
    Nat.le_trans (TimerFrame.of_heap kept).count h.armed⟩
  intro task present
  change n.tasks.get? l.tid = some task at present
  rw [tasks] at present
  change (m.setTask tid {t with phase}).task? l.tid = some task at present
  rw [task?_setTask] at present
  split at present
  · rename_i same; cases present; change t.process = l.tid.toProcessId; exact h.process t (same ▸ found)
  · exact h.process _ present

theorem FaultFrame.suffix {l m n} (h : FaultFrame l m) (time : 5+armedCount l.initial.external ≤ n) :
    5+armedCount m ≤ n := by have := h.armed; omega

end ProvableZdr.Llama2c.MapWeights
