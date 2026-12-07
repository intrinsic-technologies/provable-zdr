import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead
import ProvableZdr.Gate.Proof.Machine.Quiet.RestParkedLimit
import ProvableZdr.Gate.Proof.Machine.Extra.GroupExitStep

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra Extra.ChildTrack CallSetup Sub.ChildExecPath

/-- The pre-exec caller's fork bytes and saved setup path rule out stack growth
when the kernel copies its executable name, arguments and environment. -/
theorem parked_exec_no_growth {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 59) :
    ∀ (c : Context) (space start count remaining : Nat), c.kernel = s.external →
      (Execve.execute (Engine.syscallArguments call.entry.context)).run c ≠ .error (.input (.grewStack space start count remaining)) := by
  have mi := src.machine
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid child call engine).1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ := incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain child found
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 59) nr (by decide) (by decide) gate
  obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have bytes := birth_bytes_src Sub.SealSite.ChildGate.forkSpill Sub.SealSite.ChildGate.forkEngine before facts birth
    (last_segment (cut ▸ inv.reached)).1
  have exec : PathState.ExecReplyPath := Sub.ExecIsolation.ExecReplyPathProof.execReplyPath_of Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  rcases PathState.live_setup_path_of_bytes inv src child exec Sub.SealSite.ChildGate.outsideKept cut birth live bytes walk with out | path
  · rcases out call.task found with engine | ⟨work, exited⟩
    · exact (gate engine).elim
    · cases phase.symm.trans exited
  exact Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth call src child path pending nr

/-- Cleanup, image installation, and releasing the child's old address space
all retain the address space held by PID 1. The archived path excludes retries. -/
theorem parked_exec_space {h s w tid answers r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
  have mi := src.machine
  have pk := src.extra.prefixData mi
  obtain ⟨childId, facts⟩ := mi.procs
  obtain ⟨cur, row, phase⟩ := pendingSyscall_lookup call
  obtain ⟨parent, found, _, alive, _⟩ := mi.pid1.pid1Process.task
  have held : Sub.PhaseWindows.ChildExitRead.Pid1Held s.external :=
    ⟨parent,found,pk.bssValid.pid1Space parent found,by simp [Task.holdsResources,alive]⟩
  have clear := parked_exec_no_growth inv src call child pending nr
  rw [nr] at ran
  unfold Syscalls.execute at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at ran
  obtain ⟨last, run, kernel⟩ := Walk.runOutcome_ok ran
  rw [kernel]
  suffices result : Procs.ExecCall.Result childId r.outcome last.kernel ∧ last.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ from result.2
  apply (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExec ProvableZdr.Gate.Proof.Procs.ExecCall.driver)
    (Q := fun _ k => k.space? ⟨0⟩ = s.external.space? ⟨0⟩) _ run
  intro out mid body
  apply KernelFrame.stack_retries_with (S := fun k => k = s.external)
    (Q := fun out k => Procs.ExecCall.Result childId out k ∧ k.space? ⟨0⟩ = s.external.space? ⟨0⟩) rfl _ _ body
  · intro c id start count rem stack eq failed _
    exact (clear c id start count rem eq failed).elim
  · intro c next val eq raw
    obtain ⟨result,frame⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead
      ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead.execute)
      (Procs.HandlerState.of_machine mi facts) (.refl _) held mi.sockets cur row phase child eq raw
    exact ⟨result, frame.parent (.of_prefix pk)⟩

end ProvableZdr.Gate.Proof.QuietRest
