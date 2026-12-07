import ProvableZdr.Gate.Proof.EngineProjection.TransferPacket
import ProvableZdr.Gate.Proof.EngineProjection.ReadDestinationGrowth

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files VM Extra.EngineReplay

theorem transferPendingResult {h s tid} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (answers : List Answer) :
    Engine.step P s (.reply answers) =
      match Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
      | .error err => .ofStop (.syscall (Engine.syscallNumber call.entry.context).toNat) err
      | .ok r => Engine.completeSyscall P s tid r := by
  obtain ⟨sel,row,_⟩ := pendingSyscall_lookup call
  simp [Engine.step,sel,pending,Engine.replySyscall,Engine.seccompVerdict,src.machine.seccomp _ _ row]
  cases Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
    (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) <;> rfl

namespace TransferSource

/-- The selected task, its descriptor tables and KVM exclusion survive each stack retry.
The address space can change, but its file mappings keep the engine's copy protections. -/
theorem retry {k u : KernelData} {tid t sp}
    (g : KernelFrame.Grows k u) (cur : k.current = some tid) (row : k.currentTask? = some t)
    (vm : k.currentSpace? = some sp) (regions : ReadDestination.FileRegions sp) (no : NoKvm k) :
    u.current = some tid ∧ u.currentTask? = some t ∧ u.currentFileTable? = k.currentFileTable? ∧
    u.openFiles = k.openFiles ∧ u.pipes = k.pipes ∧ NoKvm u ∧
    ∃ dest, u.currentSpace? = some dest ∧ ReadDestination.FileRegions dest := by
  have tables := g.induct_state (A := Contracts.Attempt.SameTables k) (.refl _) fun v i a n m _ old =>
    old.trans (Contracts.Attempt.sameTables_grow v i a n m.permissions m.kind)
  have pipes : u.pipes = k.pipes := g.induct_state (A := fun v => v.pipes = k.pipes) rfl (by
    intro v i a n m _ old
    unfold StackGrowth.grow
    split <;> exact old)
  have task : u.currentTask? = k.currentTask? := by simp only [KernelData.currentTask?,
    tables.current,cur,Option.bind_some,KernelData.task?,tables.tasks]
  have fileTables : u.currentFileTable? = k.currentFileTable? := by simp only
    [KernelData.currentFileTable?,KernelData.fileTable?,task,g.quiet.tables]
  have initial : k.space? t.space = some sp := by
    simpa only [KernelData.currentSpace?,row,Option.bind_some] using vm
  have present := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
    ProvableZdr.Gate.Proof.Extra.KernelStop.growth_space) g (Option.isSome_of_eq_some initial)
  obtain ⟨dest,found⟩ := Option.isSome_iff_exists.mp present
  refine ⟨tables.current.trans cur,task.trans row,fileTables,tables.openFiles,pipes,
    Contracts.Attempt.noKvm_of_tables no tables.openFiles tables.kvm,dest,?_,?_⟩
  · simpa only [KernelData.currentSpace?,task,row,Option.bind_some] using found
  · apply ReadDestination.fileRegions_after_growth (sid := t.space) _ g dest found
    intro old hit
    cases Option.some.inj (hit.symm.trans initial)
    exact regions

/-- The standard descriptors name live, blocking pipe ends. -/
theorem pipeSite {h s tid} (src : SourceFacts h s) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid)
    (small : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ∈ [0,1,2]) :
    ∃ site : PipeQuerySite s.external (Engine.syscallArguments call.entry.context),
      site.descr.openFile.hasFlag OpenFlags.O_NONBLOCK = false ∧ (s.external.pipe? site.id).isSome = true := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨site⟩ := querySite src image cur row phase small
  have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,row]
  have table : s.external.fileTable? call.task.fileTable = some site.table := by
    simpa only [KernelData.currentFileTable?,caller,Option.bind_some] using site.files
  have visible : descriptorFile? s tid site.descr.descriptor = some site.descr.openFile := by
    simpa only [descriptorFile?,row,table,Option.bind_eq_bind,Option.bind_some,site.descr.descriptorPresent]
      using site.descr.openFilePresent
  have kind := src.machine.childFds.engine tid _ _ image.1 image.2 visible
  have flags : site.descr.openFile.status = 0 ∨ site.descr.openFile.status = 1 := by
    rcases kind with (⟨_,flags,_⟩ | ⟨_,flags,_⟩) | ⟨_,large,_⟩
    · exact .inl flags
    · exact .inr flags
    · rcases large with a | a <;> rw [site.pipe] at a <;> contradiction
  have queue := src.extra.stop.files _ _ site.descr.openFilePresent
  rw [site.pipe] at queue
  refine ⟨site,?_,queue⟩
  rcases flags with a | a <;> simp only [OpenFile.hasFlag,a] <;> decide

end TransferSource
end ProvableZdr.Gate.Proof.EngineProjectionCases
