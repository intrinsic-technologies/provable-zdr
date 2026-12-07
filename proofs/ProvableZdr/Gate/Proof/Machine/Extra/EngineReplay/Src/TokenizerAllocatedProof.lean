import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TokenizerAllocated
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TokenizerPages
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadOpenSite
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.TraceProofs.PrefixReplies

/-! # `TokenizerAllocatedAt` at a reached site

The joint half holds for every inode. The recorded source carries the allocation bound of the
machine invariant (`PageAlloc.files`, in `peerPages`). A run step keeps the file tree and
advances the cursor (`KernelFrame.run`), and a network step keeps the tree and the backing
(`network_view`, `network_child_tables`).

The standalone half uses the safety of the standalone prefix, as the other handlers of the
table do. The site's standalone state is a T1p trace of the launch (`soloTrace`). Its file
tree is the launch's (`Safe.files`), so the tokenizer row is still `tokenizerMap`, every page
of which lies below the boot root's cursor. The model row is unchanged as well. Its first page
is that root cursor (`withWeights` allocates the checkpoint there), and the walk relation keeps
the model's pages below the standalone cursor (`TrackedFile.soloAllocated`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs Spec.Llama2c LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection LinuxUserProofs.VM Llama2c.Deploy

set_option maxRecDepth 8192

/-- The allocation bound of the peer-pages field covers every inode. -/
theorem inodeAllocated_of_pageAlloc {k : KernelData} (alloc : PageAlloc k) (file : FileId) :
    InodeAllocated k file := by
  intro size ps contents i p hit
  exact alloc.files p (List.mem_flatMap.mpr ⟨(file,.known size ps),
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr contents,
    List.mem_map.mpr ⟨(i,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩⟩)

/-- The joint half, for every inode. -/
theorem siteJointAllocated {run loaded j s} (origin : ReplySiteOrigin run loaded j s) (file : FileId) :
    InodeAllocated j.external file := by
  cases origin with
  | source record =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := record
    exact inodeAllocated_of_pageAlloc src.machine.peerPages.2 file
  | afterRun record step _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := record
    have frame := KernelFrame.run src.machine step
    exact @InodeAllocated.transport _ j.external file
      (inodeAllocated_of_pageAlloc src.machine.peerPages.2 file)
      (by rw [frame.files.filesystem]) frame.limits.2
  | @afterNetwork j0 _ _ _ _ _ record step =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := record
    obtain ⟨_,_,backing,_⟩ := network_child_tables step
    have tree : j.external.fileSystem = j0.external.fileSystem :=
      congrArg (fun v : EngineSocketView => v.machine.external.fileSystem) (network_view step)
    exact @InodeAllocated.transport _ j.external file
      (inodeAllocated_of_pageAlloc src.machine.peerPages.2 file)
      (by rw [tree]) (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm)

/-- The site's standalone state is the state of a standalone trace from the launch. -/
theorem soloTrace {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e) :
    ∃ b req weights ds, runqLaunch gateElf b req weights run loaded ∧
      (Ladder.trace P loaded ds).state = s := by
  have current := site.joint.current
  have found := site.joint.found
  have live : jt.exitWork = none := by simp [Task.exitWork,site.joint.phase]
  cases site.origin with
  | source record =>
    obtain ⟨_,_,_,_,_,b,req,weights,_,_,_,_,_,launch,pre,source⟩ := record
    have cut := (extend_solo_prefix pre.history.admitted (source.live jt found live) []).1
    simp only [Ladder.trace,List.append_nil] at cut
    exact ⟨b,req,weights,_,launch,cut⟩
  | @afterRun _ _ input _ _ _ record jrun srun =>
    obtain ⟨_,_,_,_,_,b,req,weights,_,_,src,_,_,launch,pre,source⟩ := record
    obtain ⟨rfl,t,old,work⟩ := liveRunSource src.machine jrun current
    have cut := (extend_solo_prefix pre.history.admitted (source.live t old work) [.run input]).1
    refine ⟨b,req,weights,_,launch,cut.trans ?_⟩
    simp [Ladder.trace,srun,Ladder.exitStatus?]
  | afterNetwork record step =>
    obtain ⟨_,_,_,_,_,b,req,weights,_,_,_,_,_,launch,pre,source⟩ := record
    have before := (network_child_tables step).1
    have cut := (extend_solo_prefix pre.history.admitted
      (source.live jt (by simpa only [KernelData.task?,before] using found) live) []).1
    simp only [Ladder.trace,List.append_nil] at cut
    exact ⟨b,req,weights,_,launch,cut⟩

/-- Every tokenizer page lies below the boot root's cursor. -/
theorem tokenizerBelowRoot {minor : Nat} {i p : Nat} (hit : tokenizerMap[i]? = some p) :
    p < (bootRoot gateElf minor).backing.nextPage := by
  rw [tokenizerMap,pageMap_get] at hit
  split at hit
  · cases hit
    change 0 + BackingStore.pageCount gateElf.size + BackingStore.pageCount engineElf.size + i <
      0 + BackingStore.pageCount gateElf.size + BackingStore.pageCount engineElf.size + tokPages +
        BackingStore.pageCount marker.size
    omega
  · contradiction

/-- The standalone checkpoint starts at the boot root's cursor. -/
theorem soloModelRow {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded) :
    loaded.external.fileSystem.contents.get? 7 =
      some (.known (ckptBytes (weights.toList.drop hdrLen)).length
        (pageMap (bootRoot gateElf b.minor).backing.nextPage
          (BackingStore.pageCount (ckptBytes (weights.toList.drop hdrLen)).length))) := by
  obtain ⟨exe,choice,read,_,ok⟩ := launch.2.1.loaded
  obtain rfl := load_ok_eq_build ok (ProvableZdr.Gate.LinuxLemmas.engineElf_static _ read)
  change ((bootRoot gateElf b.minor).tree.contents.insert 7 _)[7]? = _
  rw [Std.TreeMap.getElem?_insert_self]

/-- The checkpoint has a first page. -/
theorem checkpointPages (body : List UInt8) : 0 < BackingStore.pageCount (ckptBytes body).length := by
  have head : 0 < header.length := by decide +kernel
  have size : header.length ≤ (ckptBytes body).length := by simp [ckptBytes]
  unfold BackingStore.pageCount
  exact Nat.div_pos (by omega) (by decide)

/-- The standalone half. -/
theorem siteSoloAllocated {run loaded j s jt st e} (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) : InodeAllocated s.external soloPorts.tokenizer := by
  obtain ⟨b,req,weights,ds,launch,trace⟩ := soloTrace site
  have tree : s.external.fileSystem = loaded.external.fileSystem := by
    have files := (ProvableZdr.Gate.LinuxLemmas.prefix_state (safe _ _ _ _ _ _ _ _ launch.2.1) ds).files.1
    rwa [trace] at files
  have model := soloModelRow launch
  rw [← tree] at model
  have first : (pageMap (bootRoot gateElf b.minor).backing.nextPage
      (BackingStore.pageCount (ckptBytes (weights.toList.drop hdrLen)).length))[0]? =
        some (bootRoot gateElf b.minor).backing.nextPage := by
    rw [pageMap_get,ite_eq_left (checkpointPages _)]
    rfl
  have cursor := site.related.ext.extra.inode.soloAllocated model first
  have row : s.external.fileSystem.contents.get? 5 = some (.known tokBytes.size tokenizerMap) := by
    rw [tree]; exact (TokenizerPages.solo launch).1
  exact @InodeAllocated.of_row s.external soloPorts.tokenizer _ _ row
    fun hit => Nat.lt_trans (tokenizerBelowRoot hit) cursor

/-- `TokenizerAllocatedAt`, from the safety of the standalone prefix. -/
theorem tokenizerAllocatedAt {run loaded} (safe : Llama2c.PrefixConfined engineElf) :
    TokenizerAllocatedAt run loaded :=
  fun site => ⟨siteJointAllocated site.origin _,siteSoloAllocated safe site⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
