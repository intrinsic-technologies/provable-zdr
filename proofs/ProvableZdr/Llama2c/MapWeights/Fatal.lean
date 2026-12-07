import LinuxUserProofs.VM.StoreFaultThread
import ProvableZdr.Llama2c.Basic.LowPages

/-! # The kernel facts a null store's fatal endpoint reads

The only task's process has no group exit and takes SIGSEGV's default action (`Staged`), and
no stack can grow down to page zero (`Basic.LowPages`). A store keeps both. A heap call
changes only the task's phase, the current address space and the backing store, and introduces
no mapping that grows down. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- The launch's task and process facts that a staged kill reads. -/
def Staged (k : KernelData) (tid : Tid) : Prop :=
  ∃ task proc, StagedKillAlone k tid task proc ∧ proc.groupExit=none ∧
    Engine.forcedHandler proc task Signal.SIGSEGV=none

/-- What `StoreFaultThread` reads from the kernel at a null store. -/
structure Fatal (k : KernelData) (tid : Tid) : Prop where
  staged : Staged k tid
  low : Basic.LowPages (Memory.space k)

theorem Staged.of_same {k k' : KernelData} {tid : Tid} (h : Staged k tid) (tasks : k'.tasks=k.tasks)
    (processes : k'.processes=k.processes) (notifying : k'.notifyingChild=k.notifyingChild) (sockets : k'.sockets=k.sockets) : Staged k' tid := by
  obtain ⟨task,proc,a,g,f⟩ := h
  refine ⟨task,proc,⟨?_,?_,?_,a.robust,a.outsideInit,?_,a.modeled,a.external,?_,a.zombies.of_processes processes⟩,g,f⟩
  · unfold KernelData.task?; rw [tasks]; exact a.found
  · unfold KernelData.process?; rw [processes]; exact a.group
  · rw [tasks]; exact a.alone
  · unfold KernelData.childrenOf; rw [processes]; exact a.children
  · rw [notifying]; exact a.notifying

theorem Staged.setPhase {k : KernelData} {tid : Tid} {task : Task} (h : Staged k tid) (found : k.task? tid=some task)
    (phase : Task.Phase) : Staged (k.setTask tid {task with phase}) tid := by
  obtain ⟨task₀,proc,a,g,f⟩ := h
  have e := a.found
  rw [found] at e
  cases e
  exact ⟨{task with phase},proc,⟨by rw [task?_setTask]; simp,a.group,toList_setTask_alone a.alone,a.robust,a.outsideInit,
    a.children,a.modeled,a.external,a.notifying,a.zombies.of_processes rfl⟩,g,f⟩

theorem Staged.kernelKept {m m' : KernelData} {tid : Tid} (h : Staged m tid) (cur : m.current=some tid)
    (kk : KernelKept m m') : Staged m' tid := by
  obtain ⟨t,task,phase,k,ct,found,times,eq,_,_⟩ := kk
  obtain rfl : t=tid := Option.some.inj (ct.symm.trans cur)
  have rest := timers_rest times
  have kept := h.setPhase found phase
  apply kept.of_same
  · have changed := congrArg KernelData.tasks eq
    have expired := congrArg KernelData.tasks rest
    exact changed.trans expired
  · have changed := congrArg KernelData.processes eq
    have expired := congrArg KernelData.processes rest
    exact changed.trans expired
  · have changed := congrArg KernelData.notifyingChild eq
    have expired := congrArg KernelData.notifyingChild rest
    exact changed.trans expired
  · have changed := congrArg KernelData.sockets eq
    have expired := congrArg KernelData.sockets rest
    exact changed.trans expired

theorem Fatal.backing {k : KernelData} {tid : Tid} (h : Fatal k tid) (b : BackingStore) :
    Fatal {k with backing:=b} tid := ⟨h.staged.of_same rfl rfl rfl rfl,h.low⟩

/-- A heap call from the current task keeps the fatal-store facts. -/
theorem Fatal.heap {c : HeapCall} {o : Output Value KernelData Reg.count}
    {H' : HeapState} {depth : Nat} {request : Option Nat} {tid : Tid} (h : Fatal c.call.mem tid) (cur : c.call.mem.current=some tid)
    (old : HeapWF c.E c.H) (post : HeapPost c o H' depth request)
    (header : ((0x400000:BitVec 64),0x190)∈c.E.foreign) : Fatal o.store tid :=
  ⟨h.staged.kernelKept cur post.frame.kernel,h.low.afterHeap old post header⟩

end ProvableZdr.Llama2c.MapWeights
