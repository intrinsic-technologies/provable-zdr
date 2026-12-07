import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentIO
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorWait

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

namespace ParentState
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

/-- A blocking handler saves just the issuing task's entry. -/
theorem block (reason : Wait) : Acts (Syscalls.block reason) := by
  have entry : Acts getSyscallEntry := by
    unfold getSyscallEntry
    repeat' first | with_reducible apply ParentAction.task | parent_packet
  unfold Syscalls.block
  refine ParentAction.bind entry (fun e => ?_)
  refine ParentAction.bind (ParentAction.changeTask _ ?_) (fun _ => ParentAction.ret _)
  exact fun h found => h.setTask found _

private theorem reap {base k} (h : ParentState base k) (pid parent : ProcessId) (total : ResourceUsage) :
    ParentState base ((k.reapProcess pid).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add total}) := by
  let update (p : Process) := {p with reapedUsage := p.reapedUsage.add total}
  have origins : TaskSpaceOrigins k (k.reapProcess pid) := by
    intro i t row
    simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at row
    obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp row
    refine ⟨b,hit,?_⟩
    repeat' first | rfl | split
  have first : ParentMemory k (k.reapProcess pid) := .of_tables origins
  have second : ParentMemory (k.reapProcess pid) ((k.reapProcess pid).modifyProcess parent update) :=
    .of_same (PageStep.modifyProcess (k.reapProcess pid) parent update) ⟨rfl,rfl⟩
  have safe := (Handled.reap k pid).ready h.ready
  refine ⟨(h.memory.trans first h.allocated).trans second h.allocated,h.allocated,?_,
    (Handled.modifyProcess _ parent update (fun _ => rfl)).ready safe,⟨h.free.files,h.free.vms⟩,h.sockets⟩
  intro t found
  obtain ⟨i,selected,row⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨before,was,same⟩ := origins i t row
  exact same ▸ h.caller before (by simp only [KernelData.currentTask?,show k.current = some i from selected,
    Option.bind_some,was])

private theorem usage : Acts (LinuxUser.Syscalls.Wait4.UsageChoice.read) := by
  rw [Contracts.Attempt.readUsage_def]
  repeat' parent_packet

private theorem dumpChoice : Acts LinuxUser.Syscalls.Wait4.DumpChoice.read := by
  unfold LinuxUser.Syscalls.Wait4.DumpChoice.read
  repeat' parent_packet

private theorem status (core st) : Acts ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) core st) := by
  rw [Contracts.Attempt.statusWord_def]
  cases st <;> repeat' first | exact dumpChoice | parent_packet

private theorem scan (target : WaitTarget) (addr usagePtr : BitVec 64) (nohang : Bool) :
    Acts ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usagePtr nohang) := by
  have select {α : Type} (f : α → ProcessId) (hd : α) (tl : List α) : Acts (selectChild f hd tl) := by
    unfold selectChild
    repeat' parent_packet
  have word (a : BitVec 64) (v : BitVec 32) : Acts (writeUser32 a v) := scalar 4 a v
  rw [Contracts.Attempt.doWait_def]
  with_reducible refine ParentAction.bind ParentAction.task (fun caller => ?_)
  with_reducible apply ParentAction.inspect
  intro c h
  have account (pid group : ProcessId) (total : ResourceUsage) : Acts (setKernel
      ((c.kernel.reapProcess pid).modifyProcess group (fun p => {p with reapedUsage := p.reapedUsage.add total}))) :=
    ParentAction.put (h.reap pid group total)
  repeat' first
    | with_reducible apply account
    | with_reducible apply select
    | with_reducible apply usage
    | with_reducible apply status
    | with_reducible apply write
    | with_reducible apply word
    | with_reducible apply block
    | parent_packet

theorem wait_resume (target addr usagePtr) : Acts (Wait4.resume target addr usagePtr) :=
  scan target addr usagePtr false

theorem wait_body (raw : RawArguments) : Acts (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first | with_reducible apply scan | parent_packet

end ParentState

/-- PID 1's wait4 reply preserves the child's original data, including after
a successful reap followed by a failed status or resource-usage copy. -/
theorem parent_wait_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 61)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  have start := ParentState.start mi pk (pendingSyscall_lookup call).1
  suffices post : ParentState s.external r.kernel from post.memory
  rw [number] at ran
  apply Walk.dispatch_noKvm (fun x : ParentState s.external _ => x.free)
    (handler := fun raw => growingStacks (Wait4.execute raw)) rfl _ ran
  exact fun body => (ParentState.wait_body _).retries (fun h upper => h.grow upper) start body

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
