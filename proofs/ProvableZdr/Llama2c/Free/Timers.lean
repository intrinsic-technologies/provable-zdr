import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame
import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Llama2c.Free
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- The native RET may be followed by expiries before its caller resumes. Every
    such physical store still has no armed timer reachable from this task's fds. -/
def ReturnTimers (k : KernelData) (tid : Tid) : Prop :=
  ∀ (s : KernelState), TimersExpired k s.external → ReachableTimersQuiet s tid

theorem ReturnTimers.ofState {s : KernelState} {tid} (quiet : ReachableTimersQuiet s tid) :
    ReturnTimers s.external tid := by
  intro z history
  exact Musl.Stdio.expiredReachableTimers (s:=s) history quiet

/-- An allocator changes the current task's phase, expires any permitted timers
    and updates its address space. Its descriptor table and fd identity survive. -/
theorem ReturnTimers.ofHeap {s : KernelState} {tid k}
    (cur : s.external.current=some tid) (quiet : ReachableTimersQuiet s tid)
    (frame : KernelKept s.external k) : ReturnTimers k tid := by
  obtain ⟨t,task,phase,m,current,found,expired,space,_⟩ := frame
  obtain rfl := Option.some.inj (current.symm.trans cur)
  let start : KernelState := {s with external:=s.external.setTask t {task with phase}}
  have lookup (fd) : descriptorFile? start t fd=descriptorFile? s t fd := by
    simp only [descriptorFile?,start,task?_setTask,found] <;> rfl
  have first : ReachableTimersQuiet start t := by
    intro fd f state dl selected
    rw [lookup fd] at selected
    exact quiet fd f state dl selected
  have middle : ReachableTimersQuiet {s with external:=m} t := Musl.Stdio.expiredReachableTimers (s:=start) expired first
  have maps (fd) : descriptorFile? {s with external:=k} t fd=descriptorFile? {s with external:=m} t fd := by
    rw [←space]
    rfl
  apply ReturnTimers.ofState (s:={s with external:=k})
  intro fd f state dl selected
  rw [maps fd] at selected
  exact middle fd f state dl selected

end ProvableZdr.Llama2c.Free
