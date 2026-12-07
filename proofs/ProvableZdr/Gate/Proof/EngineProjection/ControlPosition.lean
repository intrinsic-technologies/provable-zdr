import ProvableZdr.Gate.Proof.EngineProjection.ExitPosition
import ProvableZdr.Gate.Proof.Machine.Extra.IoctlReply
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectFrames
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.PrefixCore

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Extra.KernelStop

theorem mmap {k raw answers cpu r} (old : ReleaseState k)
    (ran : Syscalls.execute k 9 raw answers cpu = .ok r) : ReleaseState r.kernel := by
  apply Walk.returning_noKvm old ReleaseState.free (f := fun a => Memory.Mmap.execute (.decode a)) rfl _ ran
  apply Procs.MmapCall.body_preserves
  · intro k u h frame
    cases frame
    exact h.ofTables rfl rfl rfl
  · intro k h file
    obtain ⟨_,_,files,sockets,vms,_⟩ := BssStep.syncFile_meta k file
    exact h.ofTables files vms sockets

theorem ioctl {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 16)
    (ran : Syscalls.execute s.external 16 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.openFiles = s.external.openFiles := by
  let args := Ioctl.Arguments.decode (Engine.syscallArguments call.entry.context)
  have site : Transfers.IoctlSite args.descriptor.toNat s.external := ChildCases.ioctlSite mi call number
  have which : catalog.lookup 16 = some (fun raw => growingStacks (Ioctl.execute (.decode raw))) := rfl
  obtain ⟨last,acted,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release which ran
  have result : ∃ v grown, r.outcome = .returns v ∧ KernelFrame.Grows s.external grown ∧
      ReplyCopy.Frame grown last.kernel call.task.space := by
    apply KernelFrame.stack_retries (Q := fun out k => ∃ v grown, out = .returns v ∧
      KernelFrame.Grows s.external grown ∧ ReplyCopy.Frame grown k call.task.space) _ acted
    intro c last out growth run
    have atFd := growth.induct_state (A := Transfers.IoctlSite args.descriptor.toNat) site
      (fun _ id start count region _ prior => prior.grow id start count region.permissions region.kind)
    obtain ⟨v,rfl,same | ⟨start,source,body⟩⟩ := Transfers.ioctl_result args atFd run
    · exact ⟨v,_,rfl,growth,same ▸ ReplyCopy.Frame.refl ..⟩
    · refine ⟨v,_,rfl,growth,?_⟩
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoctlReply ProvableZdr.Gate.Proof.Extra.KernelStop.nsm_copy) c.kernel call.task (ReplyCopy.current_of_growth growth call) _ _
        (source ▸ ReplyCopy.Frame.refl ..) body
  obtain ⟨v,grown,returned,growth,copied⟩ := result
  have final := release (copied.noKvm growth mi.pid1.noKvm)
  rw [final]
  have base := congrArg KernelData.openFiles (CopyGrowth.kernel_after_growth growth)
  have copiedFiles := congrArg KernelData.openFiles copied.kernel
  exact copiedFiles.trans base

private theorem onlyParent {s : KernelState} {tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) {nr : BitVec 64}
    (number : Engine.syscallNumber call.entry.context = nr)
    (outside : nr.toNat ∉ childGateNumbers ++ Llama2c.allowedNumbers) : tid = pid1 := by
  apply Classical.byContradiction
  intro other
  exact outside (number ▸ mi.childCalls.pending_number other call)

theorem connect {h s w tid answers r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = 42)
    (ran : Syscalls.execute s.external 42 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.openFiles = s.external.openFiles := by
  obtain rfl := onlyParent src.machine call number (by decide)
  obtain ⟨grown,growth,shape,_⟩ := ConnectOps.frames call inv src.machine src.extra.stop pending number ran
  have base := congrArg KernelData.openFiles (CopyGrowth.kernel_after_growth growth)
  have selected := congrArg KernelData.openFiles shape
  exact selected.trans base

private theorem killed {k u group tid} (old : ReleaseState k)
    (effect : Contracts.Sink.ChildKillEffect k group tid u) : ReleaseState u := by
  have wake (k : KernelData) (group tid) (h : ReleaseState k) : ReleaseState (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    repeat first | exact h.ofTables rfl rfl rfl | split
  cases effect <;> first | exact old | exact (wake _ _ _ old).ofTables rfl rfl rfl

theorem kill {h s w tid answers r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 62)
    (old : ReleaseState s.external)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReleaseState r.kernel := by
  obtain rfl := onlyParent src.machine call number (by decide)
  apply Walk.dispatch_noKvm ReleaseState.free (handler := Kill.execute) rfl _ ran
  intro last out body
  obtain ⟨_,_,effect⟩ := Procs.KillCall.handlerEffect inv call number body
  exact killed old effect

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
