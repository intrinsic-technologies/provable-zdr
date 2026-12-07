import ProvableZdr.Gate.Proof.EngineProjection.ExitPosition
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecFileFrame

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs Walk Execs KernelFrame

set_option maxHeartbeats 3200000 in
private theorem execBody {k : KernelData} {tid task raw} (old : ReleaseState k)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true) :
    Outcomes (fun g => g = k) (fun _ => ReleaseState) (Execve.execute raw) := by
  -- lean-x86's execve may clear the caller's RLIMIT_NPROC flag before the open
  -- (`LinuxLemmas.Execve.limitCleared`); `LinuxLemmas.Execve.execute_walk` is the walk of a caller with no
  -- other thread, with its returns before the clear, between the two writes and after both.
  have cleared : ReleaseState (k.setTask tid (LinuxLemmas.Execve.limitCleared task)) := old.ofTables rfl rfl rfl
  have fresh : ReleaseState (k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    old.ofTables rfl rfl rfl
  intro ctx last out held ran
  refine LinuxLemmas.Execve.execute_walk (T := fun _ g => ReleaseState g) current found peersEmpty
    (fun _ => old) (fun _ _ => cleared) (fun _ => fresh) (fun work => ?_) held ran
  intro c last out same run
  exact exitEdit (Pid1Entries.FsContextExit.execComplete c.kernel work (ctx := c) (.tables rfl) run)
    (same ▸ fresh)

/-- On the gate's single-threaded exec path, the read-only checks precede the
loader commit. Both failed and successful commits use the same release walk. -/
theorem exec {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (old : ReleaseState s.external)
    (ran : Syscalls.execute s.external 59 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReleaseState r.kernel := by
  have which : catalog.lookup 59 = some (fun a => growingStacks (Execve.execute a)) := rfl
  apply Walk.dispatch_noKvm ReleaseState.free which _ ran
  intro last out wrapped
  apply stack_retries (Q := fun _ k => ReleaseState k) _ wrapped
  intro c last out growth actual
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := mi.procs
  have ctx := growth.quiet
  have before : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?,ctx.tasks] using found
  have held : HandlerState _ c.kernel := growth.induct_state (.of_machine mi facts) (fun _ _ _ _ _ _ h => h.grow ..)
  apply execBody (old.grows growth) (ctx.current.trans cur) before _ rfl actual
  rw [ExitGroupCall.members held.facts.leaders before]; simp

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
