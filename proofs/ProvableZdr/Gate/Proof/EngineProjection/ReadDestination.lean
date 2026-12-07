import ProvableZdr.Gate.Proof.EngineProjection.SoloStops

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open Extra.EngineReplay

namespace ReadDestination

/-- The only file-backed VMAs allowed in the selected engine's space are private and read-only. -/
def FileRegions (space : AddressSpace) : Prop :=
  ∀ (key : Nat) (region : AddressSpace.Region), space.regions[key]? = some region → ∀ page, region.kind.filePage? = some page →
    region.kind = .privateFile page ∧ region.permissions.write = false

theorem fileRegions_at_pending {run past s solo loaded}
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (image : EngineAt s run.tid) (call : KernelData.PendingSyscall s.external run.tid) :
    FileRegions (LinuxUserProofs.Memory.space s.external) := by
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have mode := source.context call.task row (.inr (.inr ⟨_,phase⟩))
  obtain ⟨_,rel,_⟩ := ChildMode.syscall_rel (saved := call.entry) mode (by simp [row,phase])
  obtain ⟨a,b,rho,left,right,pages⟩ := rel.ext.pages
  obtain rfl := Option.some.inj (left.symm.trans (pendingSpace image call))
  have cut := (extend_solo_prefix hist live []).1
  simp only [List.append_nil,Ladder.trace] at cut
  have mapped := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).mapped
  rw [cut] at mapped
  obtain ⟨task,found,region⟩ := Option.bind_eq_some_iff.mp right
  have taskAt : solo.external.task? run.tid = some task := by
    simpa only [KernelData.currentTask?,rel.ext.soloSelected,Option.bind_some] using found
  intro key r entry p file
  rw [pages.regions] at entry
  have only := (mapped task b taskAt region).1 key r p entry file
  exact ⟨only.1,only.2.2.1⟩

/-- The region's permissions and file kind carry through its page-offset adjustment. -/
theorem fileMapping {space : AddressSpace} (regions : FileRegions space) {v m}
    (found : space.mapping? v = some m) {page} (file : m.kind.filePage? = some page) :
    m.kind = .privateFile page ∧ m.permissions.write = false := by
  unfold AddressSpace.mapping? at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨d,_,⟨key,r⟩,atRegion,rfl⟩ := found
  have hit := (LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ atRegion).1
  have atKey := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hit
  change (r.kind.advance (v-key)).filePage? = some page at file
  change r.kind.advance (v-key) = .privateFile page ∧ r.permissions.write = false
  cases kind : r.kind <;> simp_all [AddressSpace.BackingKind.advance,AddressSpace.BackingKind.filePage?]
  all_goals first
    | exact (regions key r atKey _ (by rw [kind]; rfl)).2
    | have bad := (regions key r atKey _ (by rw [kind]; rfl)).1
      rw [kind] at bad
      contradiction

/-- A read into any user-buffer slice cannot reach the past-EOF copy gap.
A file-backed page reached by the kernel copy has write permission disabled. -/
theorem write_pastEnd {k : KernelData} {id space} (atSpace : k.space? id = some space)
    (regions : FileRegions space) (addr len : Nat) : k.pastEndStop? id .write addr len = none := by
  simp [KernelData.pastEndStop?,atSpace,guard]
  intro _ m hit writable
  cases file : m.kind.filePage? with
  | none => simp [KernelData.pastEndMayBeMapped,file]
  | some page =>
    exact False.elim (Bool.noConfusion (writable.symm.trans (fileMapping regions hit file).2))


theorem FileRegions.privateReadOnly {sp : AddressSpace} (h : FileRegions sp) : PrivateFilesReadOnly sp :=
  fun key r page atKey kind => (h key r atKey page (by rw [kind]; rfl)).2

private theorem no_shared {sp : AddressSpace} (regions : FileRegions sp) {pair : Nat × AddressSpace.Mapping}
    (mem : pair ∈ sp.mappings.toList) (target : AddressSpace.FilePage) (flag : Bool) :
    pair.2.kind ≠ .sharedFile target flag := by
  intro shared
  have mapped := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [LinuxUserProofs.Memory.getElem?_mappings] at mapped
  have impossible := (fileMapping regions mapped (page := target) (by rw [shared]; rfl)).1
  rw [shared] at impossible
  contradiction

theorem scalar_separate {k : KernelData} {ctx : Syscalls.Files.ReadTransferContext}
    (regions : FileRegions ctx.space) (regular : Syscalls.Files.ReadRegularContext k ctx) :
    regular.destinationFollowsSource = false := by
  apply Bool.eq_false_iff.mpr
  intro hazard
  obtain ⟨pair,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hazard).2
  cases kind : pair.2.kind <;> simp only [kind] at hit <;> try contradiction
  exact no_shared regions mem _ _ kind

theorem vector_separate {k : KernelData} {ctx : Syscalls.Files.ReadIovecTransferContext}
    (regions : FileRegions ctx.space) (regular : Syscalls.Files.ReadIovecRegularContext k ctx) :
    regular.destinationFollowsSource = false := by
  apply Bool.eq_false_iff.mpr
  intro hazard
  obtain ⟨buffer,_,one⟩ := List.any_eq_true.mp hazard
  obtain ⟨pair,mem,hit⟩ := List.any_eq_true.mp one
  cases kind : pair.2.kind <;> simp only [kind] at hit <;> try contradiction
  exact no_shared regions mem _ _ kind

end ReadDestination
end ProvableZdr.Gate.Proof.EngineProjectionCases
