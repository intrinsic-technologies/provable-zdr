import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeLimitHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePrlimitStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeLimitResource
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ProcessLimits
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkEngine
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkSpill
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildOutside

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls
open Extra Extra.ChildTrack Sub.ChildExecPath Sub.SealSite.ChildGate

/-- The live child's measured wrapper selects its own process, reads the pair
at 0x447bb0 and supplies no output pointer. Its process limits and the host's
NOFILE ceiling are retained from boot. -/
theorem prlimitStopped : Stopped 302 := by
  intro h s w tid answers stop inv src call pending turn number ran
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs,_⟩ := src.machine.pid1Ctx.pending found phase
    have allowed := regs.allowed
    rw [number] at allowed
    exact (by decide : (302 : Nat) ∉ _) allowed
  have gate : childExecutable s tid ≠ some 4 := by
    intro image
    have allowed := (src.machine.childCalls.engine.pending tid child call image).1.allowed
    rw [number] at allowed
    exact (by decide : (302 : Nat) ∉ _) allowed
  obtain ⟨pre,f,tail,p,ph,cut,birth,stay,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain child found
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 302) number (by decide) (by decide) gate
  have inside : ¬ Outside s tid := by
    intro outside
    rcases outside _ found with image | ⟨work,dead⟩
    · exact gate image
    · cases phase.symm.trans dead
  have frame := (SetupFrame.along_of_exec inv src child forkSpill forkEngine
    Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept cut birth stay walk).resolve_left inside
  have pid := (LimitPid.atWalk inv src child forkSpill forkEngine outsideKept cut birth stay walk).resolve_left inside
  obtain ⟨_,ip,_⟩ := pending_post .limit rfl walk.last frame.saved.dupNumber call (by rw [number]; rfl)
  let v : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have shown : taskResume? s tid = some v :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have atRet : v.pc = 0x400138 := ip
  have self : (Engine.syscallArguments call.entry.context).arg1 = 0 :=
    pid v shown (by rw [atRet]; decide +kernel)
  let args := Prlimit64.Arguments.decode (Engine.syscallArguments call.entry.context)
  have input : args.newLimit = 0x447bb0 := (frame.path.limits v shown).pair (.inr ⟨rfl,atRet⟩)
  have output : args.oldLimit = 0 := (frame.path.limits v shown).output (.inr ⟨rfl,atRet⟩)
  -- lean-x86 `cpuLimitGap`: the caller's resource (3/4/7/9/2) is never RLIMIT_CPU.
  have resource := LimitResource.HoldsResource.parked ((LimitResource.atWalk inv src child forkSpill forkEngine
    outsideKept cut birth stay walk).resolve_left inside) call ip
  have notCpu : args.resource.toNat ≠ RLIMIT_CPU := by
    simp only [LimitResource.limitResources, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at resource
    simp only [args, Prlimit64.Arguments.decode, RLIMIT_CPU, BitVec.toNat_setWidth]
    rcases resource with h | h | h | h | h <;> rw [h] <;> first | simp | decide
  obtain ⟨_,procs⟩ := src.machine.procs
  obtain ⟨⟨proc,group⟩,⟨space,mapped⟩,_⟩ := KernelFrame.task_resources procs.tasks found
    (by simp [Task.holdsResources,Task.exitWork,phase])
  have running : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,found]
  apply PrlimitStop.dispatch cur running (by simpa [KernelData.currentSpace?,running] using mapped)
    (by simpa [KernelData.currentProcess?,running] using group) (ProcessLimits.of_source inv src _ _ group)
    (descriptorCeiling_at inv src) src.machine.pid1.noKvm _ output _ notCpu ran
  · simp [Prlimit64.Arguments.decode,self]
  · intro _
    change VM.AccessOk s.external .read args.newLimit.toNat 16
    rw [input]
    exact limit_pair_readable frame.path.storage.memory call

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
