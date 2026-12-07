import ProvableZdr.Llama2c.Main.Cleanup.TransformerMapping
import ProvableZdr.Llama2c.Main.Cleanup.TransformerClose
import ProvableZdr.Llama2c.MapWeights.ReaderFrame

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Llama2c.Calls Llama2c.RunState Mallocng Composition Composition.Concrete

theorem Transformer.mappingPermissions {l H m p d o} (model : MappedModel l H m p)
    (effect : CheckpointEffect d p o) : MapWeights.Permissions (heapEnv l) d.mem o.store := by
  have header := model.2.2.1 (0x400000,0x190) List.mem_cons_self
  change p.toNat+7160352768≤0x400000 ∨ 0x400000+0x190≤p.toNat at header
  have zero : modelOutside p 0 := (checkpointInterval model.1 _).mpr (by
    change ¬(p.toNat≤0 ∧ 0<p.toNat+7160352768); omega)
  refine ⟨effect.memory.maps 0 (fun bad => bad zero),fun f i hi => effect.memory.maps _ (fun bad =>
    bad (foreignCovered model f i hi)),?_,effect.fileMappings,effect.memory.kernel.pipes,
    fun f => f.heap effect.memory.kernel⟩
  intro b hb
  have atByte := foreignCovered model (mainCodeForeign l b hb) 0 (by decide)
  exact effect.memory.maps _ (fun bad => bad (by simpa using atByte))

theorem Close.RegularSteps.space {v m k inode} (steps : RegularSteps v m k inode) : Memory.space k=Memory.space m := by
  obtain ⟨tid,cp,initial,site,dst,resume,middle,cur,pre,before,issue,nk,file,out,back,after_,last,stored,times⟩ := steps
  have middleSpace := (closeMemory cur before issue nk out back after_).1
  have expired : Memory.space k=Memory.space last := by unfold Memory.space; rw [times.memory.1]
  have same : Memory.space middle=Memory.space cp := by unfold Memory.space; rw [middleSpace]
  exact expired.trans (stored.space.trans (same.trans pre.space))

theorem Close.rawPipeBefore {k dst args inode} (effect : CloseOutcome k args 0 dst) (nk : NoKvm k)
    (regular : Musl.Stdio.DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode)) :
    ∀ id q, dst.pipe? id=some q → k.pipe? id=some q := by
  obtain ⟨table,entry,f,selected,slot,file,kind⟩ := regular
  cases effect with
  | @closed task actual e taskAt tableAt atFd _ _ =>
    obtain rfl := Option.some.inj (tableAt.symm.trans selected)
    obtain rfl := Option.some.inj (atFd.symm.trans slot)
    let mid := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have safe : NoKvm mid := ⟨nk.files,nk.vms⟩
    have seen : mid.openFiles.openFiles.get? e.openFileId=some f := file
    intro id q found
    change (if mid.openFileHeld e.openFileId then mid else releasedFileResources mid e.openFileId).pipe? id=some q at found
    split at found
    · exact found
    · simp only [releasedFileResources,releaseDriver_noKvm safe e.openFileId,seen,kind,OpenTarget.testPipe,
        KernelData.dropUnopenedPipes,KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_filter'] at found
      exact (Option.filter_eq_some_iff.mp found).1

/-- Closing a regular file can erase its open-file description. The source
    and sink queues survive that release and every interleaved timer expiry. -/
theorem Close.RegularSteps.pipeBefore {v m k inode} (steps : RegularSteps v m k inode)
    {id q} (present : k.pipe? id=some q) : m.pipe? id=some q := by
  obtain ⟨tid,cp,initial,site,dst,resume,middle,cur,pre,before,issue,nk,file,out,back,after_,last,stored,times⟩ := steps
  have expired {a b : KernelData} (e : TimersExpired a b) : b.pipes=a.pipes := by
    induction e with | refl => rfl | expire _ _ _ _ _ ih => exact ih
  have phase {a b : KernelData} {t} (e : PhaseChanged a b t) : b.pipes=a.pipes := by
    obtain ⟨_,_,_,_,_,rfl⟩ := e; rfl
  have edit {a b : KernelData} {W} (e : KeptBytes a b W) : b.pipes=a.pipes := by obtain ⟨_,rfl⟩ := e.eq; rfl
  have afterTable := (expired times).trans ((edit stored).trans ((expired after_).trans (phase back)))
  have beforeTable := (phase issue).trans ((expired before).trans (edit pre))
  have atDst : dst.pipe? id=some q := by unfold KernelData.pipe? at present ⊢; rwa [afterTable] at present
  have atSrc := Close.rawPipeBefore out nk file id q atDst
  unfold KernelData.pipe? at atSrc ⊢; rwa [beforeTable] at atSrc

theorem Transformer.mappingLow {l H m p d o} (model : MappedModel l H m p)
    (effect : CheckpointEffect d p o) (low : LaunchState.LowPages (Memory.space d.mem)) :
    LaunchState.LowPages (Memory.space o.store) := by
  have header := model.2.2.1 (0x400000,0x190) List.mem_cons_self
  change p.toNat+7160352768≤0x400000 ∨ 0x400000+0x190≤p.toNat at header
  have unchanged (page : Nat) (small : page≤0x400) :
      (Memory.space o.store).mapping? page=(Memory.space d.mem).mapping? page := by
    have outside := (checkpointInterval model.1 (page*4096)).mpr (by
      change ¬(p.toNat≤page*4096 ∧ page*4096<p.toNat+7160352768); omega)
    simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using effect.memory.maps _ (fun bad => bad outside)
  refine ⟨fun absent => low.header ((unchanged _ (by decide)).symm.trans absent),?_⟩
  intro page small mp here
  exact low.nonStack page small mp ((unchanged page small).symm.trans here)

end ProvableZdr.Llama2c.Main.Cleanup
