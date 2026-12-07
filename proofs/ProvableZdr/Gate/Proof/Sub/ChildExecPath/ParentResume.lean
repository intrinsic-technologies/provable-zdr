import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentIO
import ProvableZdr.Gate.Proof.Machine.PrefixResume

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

namespace ParentMemory

/-- Restore the scheduler's previous selection after the retry body, then
release the descriptions held by the wait. The survivor's memory is unchanged. -/
theorem release_list {k u : KernelData} {files : List OpenFileId} {es} (alloc : PageAlloc k)
    (free : VM.NoKvm k) (sockets : OnlyVsockSockets k) (ran : k.releaseOpenFilesChecked files = .ok (u,es)) :
    ParentMemory k u ∧ VM.NoKvm u := by
  -- lean-x86: the checked fold is over the pure `releaseOpenFile` behind the pipe-gap
  -- check (`LinuxLemmas.Close.releaseFold_rec`).
  have all := KernelData.releaseFold_rec
    (fun v => ParentMemory k v ∧ VM.NoKvm v ∧ OnlyVsockSockets v) ⟨.refl _, free, sockets⟩
    (fun v file _ prior _ e => by
      subst e
      have kept := release_file_pure v file prior.2.1 prior.2.2
      have frame : ParentMemory v (v.releaseOpenFile file) := .of_tables (fun _ t row =>
        ⟨t,by simpa only [KernelData.task?,kept.tasks] using row,rfl⟩) kept.spaces kept.fs kept.backing
      exact ⟨prior.1.trans frame alloc, kept.free, kept.sockets⟩)
    (KernelData.releaseOpenFilesChecked_ok ran).1
  exact ⟨all.1, all.2.1⟩

end ParentMemory

namespace ParentRetry

/-- The outer wait runs with the scheduler's original current task.
The inner operation temporarily selects PID 1 in its own address space. -/
theorem start {base k : KernelData} {task : Task} (entry : SyscallEntry) (prior : ParentMemory base k)
    (alloc : PageAlloc base) (found : k.task? pid1 = some task) (space : task.space = ⟨0⟩)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (sockets : OnlyVsockSockets k) :
    ParentState base (Resume.started k pid1 task entry) := by
  let selected : KernelData := {k with current := some pid1}
  have parent : ParentState base selected := by
    refine ⟨prior.trans (.of_same (PageStep.current k (some pid1)) ⟨rfl,rfl⟩) alloc,alloc,?_,
      ⟨ready.root,ready.init,ready.actions⟩,⟨free.files,free.vms⟩,sockets⟩
    intro t row
    change k.task? pid1 = some t at row
    cases Option.some.inj (found.symm.trans row)
    exact space
  exact parent.setTask (i := pid1) found _

theorem traced {k u : KernelData} {task entry wait} (alloc : PageAlloc k)
    (found : k.task? pid1 = some task) (space : task.space = ⟨0⟩)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (chosen : ∀ {op}, Resume.ChosenBody pid1 task entry wait op → ParentAction (ParentState k) op)
    (trace : Resume.RetryTrace k u pid1 task entry wait) : ParentMemory k u ∧ VM.NoKvm u := by
  cases trace with
  | @intro op c mid out committed es pick active ran recorded release =>
    have before := start entry (.refl k) alloc found space ready free sockets
    have acted := (chosen pick).ok (active ▸ before) ran
    have post : ParentState k committed := by
      cases recorded with
      | returns i t v sel row => exact acted.setTask row _
      | blocked | exits => exact acted
    let final := {committed with current := Resume.restoredSelection k committed out}
    have toFinal : ParentMemory k final := post.memory.trans
      (.of_same (PageStep.current committed _) ⟨rfl,rfl⟩) alloc
    obtain ⟨last, free⟩ := ParentMemory.release_list (alloc.step (toFinal.pages alloc))
      (show VM.NoKvm final from ⟨post.free.files,post.free.vms⟩) post.sockets release
    exact ⟨toFinal.trans last alloc,free⟩

theorem unwrapped {c last : Context} {v task entry wait}
    (alloc : PageAlloc c.kernel) (ready : Files.DeliveryReady c.kernel) (free : VM.NoKvm c.kernel)
    (sockets : OnlyVsockSockets c.kernel) (found : c.kernel.task? pid1 = some task) (space : task.space = ⟨0⟩)
    (phase : task.phase = .blocked entry wait) (gate : GateWait wait)
    (chosen : ∀ {op}, Resume.ChosenBody pid1 task entry wait op → ParentAction (ParentState c.kernel) op)
    (step : (resumeStep pid1).run c = .ok (v,last)) : ParentMemory c.kernel last.kernel ∧ VM.NoKvm last.kernel := by
  have waits : ∀ t e w, c.kernel.task? pid1 = some t → t.phase = .blocked e w → GateWait w := by
    intro t e w row atWait
    cases Option.some.inj (found.symm.trans row)
    obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (phase.symm.trans atWait)
    exact gate
  obtain ⟨t,e,w,was,blocked,_,_,trace⟩ := Resume.resumeStep_trace ready sockets waits step
  cases Option.some.inj (found.symm.trans was)
  obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (phase.symm.trans blocked)
  exact traced alloc found space ready free sockets chosen trace

/-- The successful unwrapped retry, through the engine's driver sweep.
This theorem is common to every gate wait. -/
theorem completed {c last : Context} {v task entry wait}
    (alloc : PageAlloc c.kernel) (ready : Files.DeliveryReady c.kernel) (free : VM.NoKvm c.kernel)
    (sockets : OnlyVsockSockets c.kernel) (found : c.kernel.task? pid1 = some task) (space : task.space = ⟨0⟩)
    (phase : task.phase = .blocked entry wait) (gate : GateWait wait)
    (chosen : ∀ {op}, Resume.ChosenBody pid1 task entry wait op → ParentAction (ParentState c.kernel) op)
    (ran : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run c = .ok (v,last)) :
    ParentMemory c.kernel last.kernel := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  rw [found] at tail
  dsimp only at tail
  obtain ⟨val,mid,step,tail⟩ := run_bind_ok tail
  obtain ⟨frame,postFree⟩ := unwrapped alloc ready free sockets found space phase gate chosen step
  have fin := Transfers.run_get_bind tail
  split at fin
  · obtain ⟨_,next,sweep,done_⟩ := run_bind_ok fin
    cases done_
    change Kvm.releaseUnheld _ mid = .ok (_,_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ postFree.allKvmReferenced] at sweep
    cases sweep
    exact frame
  · cases fin; exact frame

end ParentRetry
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
