import ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth
import ProvableZdr.Gate.TraceProofs.GeneratedRun
import ProvableZdr.Gate.Proof.Files.AttemptProcesses
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.LinuxLemmas.SpecSafety
import LinuxUserProofs.Memory.Regions

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open Fields.File7 (regionFile)

/-- Every file-backed region of the selected engine maps the checkpoint. -/
def CheckpointRegions (sp : AddressSpace) (model : FileId) : Prop :=
  ∀ (key : Nat) (r : AddressSpace.Region), sp.regions[key]? = some r → ∀ id, regionFile r.kind = some id → id = model

private theorem mappingFile {sp : AddressSpace} {model page m}
    (old : CheckpointRegions sp model) (hit : sp.mapping? page = some m) {id}
    (file : regionFile m.kind = some id) : id = model := by
  unfold AddressSpace.mapping? at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,⟨key,r⟩,atPage,rfl⟩ := hit
  have row := (LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ atPage).1
  apply old key r (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row)
  change regionFile (r.kind.advance (page-key)) = some id at file
  rw [(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth ProvableZdr.Gate.Proof.Fields.File7.advance_file)] at file
  exact file

theorem CheckpointRegions.ofPrefix {loaded tid ports ds t sp} (safe : Llama2c.PrefixSafe loaded tid ports)
    (row : (Ladder.trace P loaded ds).state.external.task? tid = some t)
    (found : (Ladder.trace P loaded ds).state.external.space? t.space = some sp) :
    CheckpointRegions sp ports.model := by
  intro key r entry id file
  obtain ⟨p,kind,rfl⟩ := Option.map_eq_some_iff.mp file
  exact ((ProvableZdr.Gate.LinuxLemmas.prefix_state safe ds).mapped t sp row found).1 key r p entry kind |>.2.1

private theorem mappedRegions {sp : AddressSpace} {model start base n perms kind}
    (old : CheckpointRegions sp model) (allowed : ∀ id, regionFile kind = some id → id = model) :
    CheckpointRegions (sp.mapPages start base n perms kind true) model := by
  intro key r found id file
  by_cases zero : n = 0
  · subst n
    exact old key r (by simpa [AddressSpace.mapPages,AddressSpace.mapRegion] using found) id file
  by_cases same : key = start
  · subst key
    unfold AddressSpace.mapPages at found
    rw [VM.mapRegion_regions _ _ _ _ zero,Std.TreeMap.getElem?_insert_self] at found
    cases found; exact allowed id file
  obtain ⟨oldKey,q,entry,piece⟩ := (privconst% LinuxUserProofs.VM.StackGrowth LinuxUserProofs.VM.mapPages_region_origin)
    sp start base n perms kind true zero key r found same
  have eq := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth ProvableZdr.Gate.Proof.Fields.File7.piece_file) piece
  exact old oldKey q entry id (eq ▸ file)

set_option quotPrecheck false in
local notation "mergeStack" => privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.mergedRegions

expose_eqn LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.mergedRegions as merged_stack_files

private theorem mergedRegions {sp : AddressSpace} {model} (old : CheckpointRegions sp model) (start count : Nat) :
    CheckpointRegions {sp with regions := mergeStack sp.regions start count} model := by
  intro key r found id file
  change (mergeStack sp.regions start count)[key]? = some r at found
  rw [merged_stack_files] at found
  split at found
  · rename_i added previous left right
    dsimp only at found
    split at found
    · exact old key r found id file
    · rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found; exact old start added left id file
      · rw [Std.TreeMap.getElem?_erase] at found
        split at found <;> first | contradiction | exact old key r found id file
  · exact old key r found id file

private theorem growRegions {k : KernelData} {sid sp limits address start n perms kind model}
    (found : k.space? sid = some sp) (old : CheckpointRegions sp model)
    (outcome : StackGrowth.outcome k sid limits address = .grows start n perms kind) :
    ∀ dst, (StackGrowth.grow k sid start n perms kind).space? sid = some dst → CheckpointRegions dst model := by
  intro dst atNew
  by_cases zero : n = 0
  · subst n
    have same : sp = dst := Option.some.inj (found.symm.trans (by simpa [StackGrowth.grow] using atNew))
    exact same ▸ old
  have allowed : ∀ id, regionFile kind = some id → id = model := by
    simp only [StackGrowth.outcome,found] at outcome
    split at outcome <;> try contradiction
    split at outcome <;> try contradiction
    rename_i index next located
    split at outcome <;> try contradiction
    split at outcome <;> try contradiction
    obtain ⟨_,_,rfl,rfl⟩ := StackGrowth.Outcome.grows.inj outcome
    have prior := mapping_of_next located
    exact fun _ file => mappingFile old prior file
  obtain ⟨row,_⟩ := (privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.growSpace)
    found start n perms kind zero
  cases Option.some.inj (atNew.symm.trans row)
  exact mergedRegions (mappedRegions old allowed) start n

private def RegionsAt (model : FileId) (sid : AddressSpaceId) (k : KernelData) : Prop :=
  ∀ sp, k.space? sid = some sp → CheckpointRegions sp model

private theorem cowRegions {k u tid trap sid model}
    (cow : Attempt.repairWrite? k tid trap = some u) (old : RegionsAt model sid k) : RegionsAt model sid u := by
  unfold Attempt.repairWrite? at cow
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cow
  obtain ⟨_,_,t,_,_,_,_,_,mid,copy,rfl⟩ := cow
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨_,_,⟨m,backing⟩,_,rfl⟩ := copy
  intro sp found
  change (k.spaces.modify t.space _)[sid]? = some sp at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · rename_i eq
    have same : t.space = sid := Std.LawfulEqCmp.eq_of_compare eq
    obtain ⟨before,row,rfl⟩ := Option.map_eq_some_iff.mp found
    exact old before (same ▸ row)
  · exact old _ found

private theorem stackRegions {k u tid trap fails sid model}
    (grown : Attempt.growStack? k tid trap fails = some u) (old : RegionsAt model sid k) : RegionsAt model sid u := by
  obtain ⟨_,_,t,start,n,perms,kind,_,outcome,rfl⟩ := growStack?_eq_some grown
  intro dst atNew
  change (StackGrowth.grow k t.space start n perms kind).space? sid = some dst at atNew
  by_cases same : t.space = sid
  · rw [← same] at atNew
    cases found : k.space? t.space with
    | none => simp [StackGrowth.outcome,found] at outcome
    | some sp => exact growRegions found (old sp (same ▸ found)) outcome dst atNew
  · apply old dst
    change (StackGrowth.grow k t.space start n perms kind).spaces[sid]? = some dst at atNew
    unfold StackGrowth.grow at atNew
    split at atNew <;> try exact atNew
    have off : compare t.space sid ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
    simpa only [KernelData.space?,Std.TreeMap.get?_eq_getElem?,KernelData.modifySpace,KernelData.mapFreshPages,KernelData.allocateZeroed,KernelData.allocate,Std.TreeMap.getElem?_modify,off,ite_false] using atNew

/-- Even a final unrepaired trap can follow several successful stack-growth or
copy-on-write retries. Every file mapping at that endpoint still names the
checkpoint selected at instruction entry. -/
theorem trapRegions {s u tid trap i model} (sr : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s sr i = .trap trap u) (old : CheckpointRegions sr.space model)
    {next sp} (row : u.external.task? tid = some next) (space : u.external.space? next.space = some sp) :
    CheckpointRegions sp model := by
  have origin := taskSpaceOrigins_attemptRun P sr i (fun _ _ => {}) (generatedPassFrame_of_platform generatedPlatformFrame i)
  rw [ran] at origin
  obtain ⟨prior,entry,eq⟩ := origin tid next row
  cases Option.some.inj ((TaskAt.lookup sr.toTaskAt).symm.trans entry)
  rw [← eq] at space
  have keep := Files.attempt_relation (fun k v => RegionsAt model sr.task.space k → RegionsAt model sr.task.space v)
    (fun first next => next ∘ first)
    (fun k v tsc fault pass => by
      obtain ⟨back,same | ⟨_,_,_,_,_,_,same⟩⟩ := (generatedPlatformFrame k v tsc fault pass).changes <;>
        rw [same] <;> exact id)
    (fun cow => cowRegions cow) (fun grow => stackRegions grow) i sr (.inr (.inr ⟨trap,ran⟩))
  apply keep _ sp space
  intro before atStart
  have entry : s.external.space? sr.task.space = some sr.space := (Option.some_get sr.spacePresent).symm
  cases Option.some.inj (entry.symm.trans atStart)
  exact old

/-- File-end tests at a paired trap read only the checkpoint inode, including
after one or more stack extensions during that instruction. -/
theorem mappedEndsOfCheckpoint {a b j s model} (regions : a.regions = b.regions)
    (only : CheckpointRegions b model) (checkpoint : fileEndFacts j model = fileEndFacts s model) :
    MappedFileEnds a j s := by
  intro addr m page hit _ kind
  have onJoint : CheckpointRegions a model := by simpa only [CheckpointRegions,regions] using only
  have eq := mappingFile onJoint hit (id := page.file) (by simp [regionFile,kind])
  simpa only [eq] using checkpoint

end ProvableZdr.Gate.Proof.Extra.EngineReplay
