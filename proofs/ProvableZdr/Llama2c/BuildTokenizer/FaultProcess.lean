import ProvableZdr.Llama2c.BuildTokenizer.DataLimit
import ProvableZdr.Llama2c.Calls.DataBudget.Process
import ProvableZdr.Linux.LoaderState
import LinuxUserProofs.VM.StoreFaultThread

namespace ProvableZdr.Llama2c.BuildTokenizer
open X86 X86.Machine LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Spec.Llama2c

/-- The process allows at least the 5 GiB data limit. -/
def DataSoft (proc : LinuxUser.Process) : Prop :=
  ∀ lim, proc.limits[RLIMIT_DATA]? = some lim → 5368709120 ≤ lim.soft.toNat

/-- Process facts shared by the tokenizer's fatal store instructions, and its
data limit, which no tokenizer step changes. -/
def FaultProcess (m : KernelData) (tid : Tid) : Prop :=
  ∃ task proc, StagedKillAlone m tid task proc ∧ proc.groupExit=none ∧
    Engine.forcedHandler proc task Signal.SIGSEGV=none ∧ DataSoft proc

theorem FaultProcess.dataLimit {m tid} (h : FaultProcess m tid) (cur : m.current=some tid) : TokDataLimit m := by
  obtain ⟨task,proc,alone,_,_,soft⟩ := h
  intro p lim selected limits
  have : m.currentProcess? = some proc := by
    simp [KernelData.currentProcess?,KernelData.currentTask?,cur,alone.found,alone.group]
  rw [this] at selected; cases selected
  exact soft lim limits

theorem FaultProcess.kept {m n tid W} (h : FaultProcess m tid) (frame : KeptBytes m n W) :
    FaultProcess n tid := by
  obtain ⟨_,rfl⟩ := frame.eq
  obtain ⟨task,proc,h,group,fatal⟩ := h
  exact ⟨task,proc,⟨h.found,h.group,h.alone,h.robust,h.outsideInit,h.children,h.modeled,h.external,
    h.notifying,h.zombies⟩,group,fatal⟩

/-- Allocator syscalls can replace the current task's phase and mappings.
    The parent, group-exit and signal fields survive those replacements. -/
theorem FaultProcess.afterHeap {m n tid} (h : FaultProcess m tid) (cur : m.current=some tid)
    (frame : KernelKept m n) : FaultProcess n tid := by
  obtain ⟨task,proc,h,group,fatal⟩ := h
  obtain ⟨t,t0,phase,current,found,tasks⟩ := frame.tasks
  obtain rfl := Option.some.inj (current.symm.trans cur)
  obtain rfl := Option.some.inj (found.symm.trans h.found)
  have entry : n.task? t=some {t0 with phase} := by
    change n.tasks.get? t=_
    rw [tasks]
    change (m.setTask t _).task? t=_
    rw [task?_setTask,ite_eq_left rfl]
  have notify : n.notifyingChild=m.notifyingChild :=
    KernelKept.field_eq KernelData.notifyingChild (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) frame
  refine ⟨{t0 with phase},proc,⟨entry,?_,?_,h.robust,h.outsideInit,?_,h.modeled,h.external,
    notify.trans h.notifying,h.zombies.of_processes frame.processes⟩,group,fatal⟩
  · change n.processes.get? t0.process=_
    rw [frame.processes]; exact h.group
  · rw [tasks]; exact toList_setTask_alone h.alone
  · unfold KernelData.childrenOf; rw [frame.processes]; exact h.children

end ProvableZdr.Llama2c.BuildTokenizer
