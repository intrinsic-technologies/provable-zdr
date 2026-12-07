import ProvableZdr.Gate.Proof.EngineProjection.TransferSource
import ProvableZdr.Gate.Proof.EngineProjection.SeekStops
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenRetry

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay

/-- The tokenizer has its boot contents. The checkpoint has the recorded EOF and
its open description witnesses that its metadata is present. -/
private theorem known {h s w id entry f n} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (which : id = 7 ∨ id = 5) (opened : s.external.openFiles.openFiles.get? entry = some f)
    (target : f.target = .file id) (eof : fileEndFacts s.external 7 = (false,some n)) :
    ∃ md size pages, s.external.fileSystem.metadata.get? id = some md ∧ md.kind = .regular ∧
      md.fileSystemType = some .tmpfs ∧ s.external.fileSystem.contents.get? id = some (.known size pages) := by
  rcases which with rfl | rfl
  · cases present : s.external.fileSystem.metadata.get? 7 with
    | none =>
      have bound := src.extra.modelCursor.refs.opened (entry,f) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr opened)
      simp only [target,src.extra.modelCursor.absent present] at bound
      exact (Nat.lt_irrefl _ bound).elim
    | some md =>
      have flags := src.machine.file7.metadata md present
      have len := congrArg Prod.snd eof
      cases data : s.external.fileSystem.contents.get? 7 with
      | none => simp only [fileEndFacts,data,Option.bind_none,reduceCtorEq] at len
      | some content =>
        cases content with
        | unknown => simp only [fileEndFacts,data,Option.bind_some,reduceCtorEq] at len
        | known size pages => exact ⟨_,_,_,rfl,flags.regular,flags.tmpfs,rfl⟩
  · obtain ⟨md,pages,found,_,_⟩ := Files.exec_tokenizer inv.reached (fun e m => (inv.edges e m).files)
    exact ⟨_,_,pages,md,rfl,rfl,found⟩

theorem source {h s w tid fd f n} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid) (high : 3 ≤ fd)
    (visible : descriptorFile? s tid fd = some f) (eof : fileEndFacts s.external 7 = (false,some n)) :
    ∃ (table : FileTable) (file : FileContext s.external table), ∃ size pages,
      s.external.currentFileTable? = some table ∧ file.descriptor = fd ∧
      file.metadata.kind = .regular ∧ file.metadata.fileSystemType = some .tmpfs ∧
      s.external.fileSystem.contents.get? file.file = some (.known size pages) := by
  obtain ⟨id,which,target⟩ : ∃ id, (id = 7 ∨ id = 5) ∧ f.target = .file id := by
    rcases src.machine.childFds.engine tid fd f image.1 image.2 visible with stdio | ⟨_,target | target,_⟩
    · rcases stdio with ⟨z,_⟩ | ⟨o | o,_⟩ <;> simp_all
    · exact ⟨7,.inl rfl,target⟩
    · exact ⟨5,.inr rfl,target⟩
  obtain ⟨sel,row,_⟩ := pendingSyscall_lookup call
  obtain ⟨table,tbl⟩ := pendingTable src image call
  have curr : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,sel,row,tbl]
  obtain ⟨slot,entry,opened⟩ : ∃ slot, table.descriptors.get? fd = some slot ∧
      s.external.openFiles.openFiles.get? slot.openFileId = some f := by
    simpa only [descriptorFile?,row,tbl,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] using visible
  obtain ⟨md,size,pages,mdAt,regular,tmpfs,data⟩ := known inv src which opened target eof
  exact ⟨table,⟨⟨fd,slot,f,entry,opened⟩,id,md,target,mdAt⟩,size,pages,curr,rfl,regular,tmpfs,data⟩

theorem retryAllocated {s tid} {u : KernelData} (mi : MachineInv s) (child : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (g : KernelFrame.Grows s.external u)
    {sp} (vm : u.currentSpace? = some sp) : MappedPagesAllocated sp u.backing := by
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  have here : u.task? tid = some call.task := by simpa only [KernelData.task?,g.quiet.tasks] using row
  have sid : u.space? call.task.space = some sp := by
    simpa only [KernelData.currentSpace?,KernelData.currentTask?,g.quiet.current,cur,Option.bind_some,here] using vm
  have alloc := g.induct_state (A := PageAlloc) mi.peerPages.2 fun _ _ _ _ _ bound pre =>
    pre.step (PageStep.retryGrowth bound pre)
  have low := (alloc.peers tid call.task child here).2 sp sid
  intro v m p mapped backed
  unfold AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at mapped
  obtain ⟨data,raw,⟨_,_⟩,_,rfl⟩ := mapped
  apply decide_eq_true
  apply low v p
  change sp.pages[v]? = some data at raw
  rw [raw]
  exact backed

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
