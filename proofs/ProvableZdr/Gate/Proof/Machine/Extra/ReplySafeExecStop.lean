import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCatalog
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkSpill
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkEngine
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildOutside

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Extra Extra.ChildTrack Sub.ChildExecPath Sub.SealSite.ChildGate Sub.ExecIsolation.ExecReplyPathProof

/-- The pending non-engine exec is on the setup path of the archived fork. -/
theorem pathAt {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    (nr : Engine.syscallNumber call.entry.context = 59) : PathState s tid := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨child,_⟩ := child_start src.machine call nr
  have gate : childExecutable s tid ≠ some 4 := by
    intro image
    unfold childExecutable at image
    simp [engineTurn,actor,call.selected,child,image] at turn
  obtain ⟨pre,f,tail,p,ph,cut,birth,stay,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain child found
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 59) nr (by decide) (by decide) gate
  have inside : ¬ Outside s tid := by
    intro outside
    rcases outside _ found with image | ⟨work,dead⟩
    · exact gate image
    · cases phase.symm.trans dead
  exact ((SetupFrame.along_of_exec inv src child forkSpill forkEngine
    Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept cut birth stay walk).resolve_left inside).path

/-- The retry driver handles the measured copy without growing a stack. A
returning errno keeps the live caller through the KVM release sweep. -/
theorem dispatch {h s w tid answers why} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (turn : engineTurn s (.reply answers) = false) (nr : Engine.syscallNumber call.entry.context = 59)
    (body : ∀ err, (Execve.execute (Engine.syscallArguments call.entry.context)).run
      ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .error err → Boot.QuietStop err)
    (failed : execute s.external 59 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .error why) :
    Boot.QuietStop why := by
  let op := Execve.execute (Engine.syscallArguments call.entry.context)
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let first := {c with failedGrowths := some []}
  obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨child,leader,only,init,initRow,holds,differs,apart⟩ := child_start src.machine call nr
  have path := pathAt inv src call turn nr
  have noGrowth {err} (ran : op.run first = .error err) (id start count left) :
      err ≠ .input (.grewStack id start count left) := by
    rintro rfl
    exact Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth call src child path pending nr first _ _ _ _ rfl ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  cases ran : op.run first with
  | error err =>
    have bad := VM.growingStacks_run_error op c err ran (noGrowth ran)
    apply catalogStopped which _ _ failed
    · intro stop refused
      cases refused.symm.trans bad
      exact body _ ran
    · intro v last ok; cases ok.symm.trans bad
  | ok result =>
    obtain ⟨out,mid⟩ := result
    have good := VM.growingStacks_run_ok op c mid out ran
    apply catalogStopped which _ _ failed
    · intro err refused; cases refused.symm.trans good
    · intro v last ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (good.symm.trans ok))
      obtain ⟨_,facts⟩ := src.machine.procs
      have post := (execute_returns (init := init) src.machine.sockets sel row child leader only
        (fun q t seen same => congrArg ProcessId.leaderTid ((facts.leaders _ _ seen).symm.trans
          (same.trans (facts.leaders _ _ row)))) initRow apart holds differs rfl ran).2 v rfl
      -- lean-x86: a returning `execve` may first clear the caller's RLIMIT_NPROC flag;
      -- each of the three kernels keeps the KVM tables and the caller's row.
      rcases post with same | cleared | refresh
      · rw [same]
        exact ⟨src.machine.pid1.noKvm,by simp [KernelData.currentTask?,sel,row]⟩
      all_goals
        first | rw [cleared] | rw [refresh]
        exact ⟨⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩,
          by simp [KernelData.currentTask?,setTask_current,sel,task?_setTask]⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
