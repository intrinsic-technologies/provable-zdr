import ProvableZdr.Gate.Proof.EngineProjection.CheckpointBadFd
import ProvableZdr.Gate.Proof.EngineProjection.CheckpointHost
import ProvableZdr.Gate.Proof.EngineProjection.SeekStops
import ProvableZdr.Gate.Proof.EngineProjection.AnonMapStops

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory LinuxUserProofs.VM

private theorem liveCheckpointPacket {h s w tid n} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (eof : fileEndFacts s.external 7 = (false,some n))
    (answers : List Answer) (cpu : CpuInfo) : CheckpointPacket s.external answers cpu := by
  have site := pendingSite inv image call
  have current : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,site.current,site.found]
  have space := pendingSpace image call
  cases visible : descriptorFile? s tid 3 with
  | none =>
    obtain ⟨table,tbl⟩ := pendingTable inv.sourceFacts image call
    have files : s.external.currentFileTable? = some table := by simp [KernelData.currentFileTable?,current,tbl]
    apply badCheckpointPacket current space files site.kvm none _ (by simp) answers cpu
    intro c
    unfold descriptorContext?
    split
    · rfl
    · next entry slot =>
      have absent : s.external.openFiles.openFiles.get? entry.openFileId = none := by
        simpa only [descriptorFile?,site.found,tbl,Option.bind_eq_bind,Option.bind_some,slot] using visible
      split
      · rfl
      · next _ opened => rw [absent] at opened; contradiction
  | some f =>
    obtain ⟨table,file,size,files,slot,opened,regular,tmpfs,_,pages,known⟩ :=
      engineRegularData inv image call (by decide : 3 ≤ 3) visible eof
    have fd : table.descriptors.get? 3 = some file.entry := slot ▸ file.descriptorPresent
    cases path : file.openFile.hasFlag OpenFlags.O_PATH with
    | true =>
      apply badCheckpointPacket current space files site.kvm (some file.toDescriptorContext) _ _ answers cpu
      · intro c
        rw [← slot]
        exact descriptorContext_run _ _ _ _ _ _ file.descriptorPresent file.openFilePresent
      · intro d equal
        cases Option.some.inj equal
        exact ⟨path,file.file,file.targetIsFile⟩
    | false =>
      let atFile : MmapRegularSite s.external checkpointArgs file.file :=
        ⟨call.task,table,file.entry,file.openFile,file.metadata,size,pages,current,space,files,fd,
          file.openFilePresent,file.targetIsFile,path,file.metadataPresent,regular,known,
          checkpoint_not_hugetlbfs file.metadataPresent tmpfs⟩
      exact regularCheckpointPacket atFile site.kvm (chargeAllowed inv inv.sourceFacts _)
        (checkpointNoWait atFile regular tmpfs) answers cpu

/-- The read-only checkpoint mapping either rejects the packet or completes
at the selected live engine, including when fd 3 is absent or unusable. -/
theorem checkpointMapSafe {h s w tid n answers} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = Mmap.number)
    (nonanon : Mmap.supported (Mmap.Arguments.decode (Engine.syscallArguments call.entry.context)) ≠ true)
    (eof : fileEndFacts s.external 7 = (false,some n)) : Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  have site := pendingSite inv image call
  have recipe := remainingMmap inv.sourceFacts image call number nonanon
  have raw : Engine.syscallArguments call.entry.context = checkpointRaw := by
    cases a : Engine.syscallArguments call.entry.context with
    | mk a1 a2 a3 a4 a5 a6 =>
      rw [a] at recipe
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := recipe
      rfl
  rw [pendingResult inv call pending,number,raw]
  change Quiet.SafeResult (match Syscalls.execute s.external Mmap.number checkpointRaw answers profileCpu with
    | .error err => .ofStop (.syscall Mmap.number.toNat) err
    | .ok r => Engine.completeSyscall P s tid r)
  let body := Outcome.returns <$> Mmap.execute checkpointArgs
  rcases liveCheckpointPacket inv image call eof answers profileCpu with ⟨err,rejected⟩ | ⟨v,u,rest,ran,normal,same,tasks,no⟩
  · have stop : Syscalls.execute s.external Mmap.number checkpointRaw answers profileCpu = .error (.input err) :=
      runOutcome_release_error _ _ body _ (by simp only [body,StateT.run_map,rejected]; rfl)
    rw [stop]; trivial
  · have select := same.trans site.current
    have found : u.task? tid = some call.task := by simpa only [KernelData.task?,tasks] using site.found
    have dispatch : Syscalls.execute s.external Mmap.number checkpointRaw answers profileCpu =
        if rest = [] then .ok ⟨.returns v,u,[]⟩ else .error (.input .extra) :=
      runOutcome_release_rest _ _ _ _ body _ (by simp only [body,StateT.run_map,ran]; rfl)
        no.allKvmReferenced (by simp [KernelData.currentTask?,select,found])
    by_cases empty : rest = []
    · rw [dispatch,ite_eq_left empty]
      obtain ⟨ref,atRef,task,_⟩ := pendingSyscall?_of select found site.phase
      apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
        inv.sourceFacts.machine.childCalls.rseq
      exact ⟨normal,ref,atRef,task ▸ site.quiet,task ▸ site.refresh⟩
    · rw [dispatch,ite_eq_right empty]; trivial

end ProvableZdr.Gate.Proof.EngineProjectionCases
