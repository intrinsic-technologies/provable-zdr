import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Contracts.Cleanup.OpenNsm
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs

/-! # Boot ledger: an `mmap` reply keeps the NSM log

`mmap_body_keeps`: the `mmap` handler body keeps the NSM log and the task map (it changes only
memory, through `MemoryFrame`, and file contents through `syncFile`). `mmap_reply_nsm`: an
accepted PID-1 `mmap` reply keeps the NSM log, through the driver sweep and the return. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

namespace K2a

/-- The NSM log and the task map. -/
def logTasks (k : KernelData) := (k.drivers.nsmRequests, k.tasks)

theorem fill_logTasks (k : KernelData) (file indices) :
    logTasks (k.fillHoles file indices) = logTasks k := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => logTasks u = logTasks k) _ _ rfl
  intro u ih _ _
  repeat' first | exact ih | split

theorem sync_logTasks (k : KernelData) (file) : logTasks (k.syncFile file) = logTasks k := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill_logTasks k file _

theorem mmap_body_keeps (N : Array (List UInt8)) (T : Std.TreeMap Tid LinuxUser.Task compare) (args) :
    Files.WriteActions.KernelKeeps (fun k => k.drivers.nsmRequests = N ∧ k.tasks = T)
      (Memory.Mmap.execute args) :=
  Procs.MmapCall.body_preserves (S := fun k => k.drivers.nsmRequests = N ∧ k.tasks = T)
    (fun old frame => by cases frame; exact old)
    (fun {k} old file => by
      have e := sync_logTasks k file
      exact ⟨(congrArg Prod.fst e).trans old.1, (congrArg Prod.snd e).trans old.2⟩) args

theorem mmap_reply_nsm {h s w u answers es c} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 9) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨res, dispatch, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at dispatch
  have which : catalog.lookup 9 = some (Handler.returning fun raw =>
    Memory.Mmap.execute (Memory.Mmap.Arguments.decode raw)) := rfl
  obtain ⟨value, last, _, _, ran, out, sweep, result⟩ := Files.dispatch_return which dispatch
  obtain ⟨last', ran', _, tasksR⟩ := Cleanup.OpenEvents.dispatch_outcome_frame which dispatch
  have handler := mmap_body_keeps s.external.drivers.nsmRequests s.external.tasks _ ⟨rfl, rfl⟩ ran
  have same : last' = last := by
    have r2 := ran'
    simp only [Handler.returning, StateT.run_map] at r2
    rw [ran] at r2
    simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at r2
    exact r2.2.symm
  subst same
  have log := congrArg Prod.fst
    ((privconst% ProvableZdr.Gate.Contracts.Cleanup.OpenNsm ProvableZdr.Gate.Proof.Cleanup.OpenLog.driver_logOf) sweep)
  have resLog : res.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests := by
    rw [result]; exact log.trans handler.1
  have quiet : ∀ t, res.kernel.task? pid1 = some t → t.signalPending = false := fun _ got =>
    inv.endpoint.pid1Quiet.not_pending (by
      simpa only [KernelData.task?, tasksR, handler.2] using got)
  exact (Cleanup.completed_reply_value out quiet complete).2.2.2.trans resLog

end K2a
end ProvableZdr.Gate.Proof.Boot
