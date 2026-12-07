import ProvableZdr.Gate.Proof.EngineProjection.ReadDestination
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.TrapFiles
import ProvableZdr.Gate.Proof.Machine.Cut.LowPages
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadDestination
open LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open Extra.EngineReplay

private def ReadOnly (kind : AddressSpace.BackingKind) (perm : AddressSpace.Permissions) : Prop :=
  ∀ page, kind.filePage? = some page → kind = .privateFile page ∧ perm.write = false

private theorem advance {kind perm} (h : ReadOnly kind perm) (offset : Nat) :
    ReadOnly (kind.advance offset) perm := by
  intro p atFile
  cases kind <;> simp_all [AddressSpace.BackingKind.advance,AddressSpace.BackingKind.filePage?,ReadOnly]

private theorem keptPiece {key f start count : Nat} {r q : AddressSpace.Region} (h : ReadOnly r.kind r.permissions)
    (piece : (key,q) ∈ AddressSpace.Region.outside r f start count) : ReadOnly q.kind q.permissions := by
  by_cases far : f+r.pageCount ≤ start ∨ start+count ≤ f
  · rw [VM.outside_of_apart r far] at piece
    cases List.mem_singleton.mp piece
    exact h
  simp [AddressSpace.Region.outside,far] at piece
  rcases piece with left | right
  · rw [left.2.2]
    exact advance h _
  · rw [right.2.2]
    exact advance h _

private theorem mapped {sp : AddressSpace} {start base n perm kind} (old : FileRegions sp)
    (added : ReadOnly kind perm) : FileRegions (sp.mapPages start base n perm kind true) := by
  intro key r atKey
  by_cases zero : n = 0
  · subst n
    exact old key r (by simpa [AddressSpace.mapPages,AddressSpace.mapRegion] using atKey)
  by_cases same : key = start
  · subst key
    unfold AddressSpace.mapPages at atKey
    rw [VM.mapRegion_regions _ _ _ _ zero,Std.TreeMap.getElem?_insert_self] at atKey
    cases atKey; exact added
  obtain ⟨j,q,orig,piece⟩ := (privconst% LinuxUserProofs.VM.StackGrowth LinuxUserProofs.VM.mapPages_region_origin)
    sp start base n perm kind true zero key r atKey same
  exact keptPiece (old j q orig) piece

set_option quotPrecheck false in
local notation "merged" => privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.mergedRegions

private theorem merge {sp : AddressSpace} (h : FileRegions sp) (start n : Nat) :
    FileRegions {sp with regions := merged sp.regions start n} := by
  intro key r found
  change (merged sp.regions start n)[key]? = some r at found
  rw [merged_stack_files] at found
  split at found
  · rename_i added previous left right
    dsimp only at found
    split at found
    · exact h key r found
    · rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found; exact h start added left
      · rw [Std.TreeMap.getElem?_erase] at found
        split at found <;> first | contradiction | exact h key r found
  · exact h key r found

/-- Stack growth copies the VMA kind and permissions at its upper boundary. Every
retry therefore retains the file protections established at syscall entry. -/
theorem fileRegions_after_growth {k u : KernelData} {sid}
    (old : ∀ sp, k.space? sid = some sp → FileRegions sp) (growth : KernelFrame.Grows k u) :
    ∀ sp, u.space? sid = some sp → FileRegions sp := by
  apply growth.induct_state (A := fun v => ∀ sp, v.space? sid = some sp → FileRegions sp) old
  intro v id start n m upper previous dst atDst
  by_cases diff : id = sid
  · subst id
    obtain ⟨sp,vm,atUpper⟩ := Option.bind_eq_some_iff.mp upper
    have before := previous sp vm
    have added : ReadOnly m.kind m.permissions := fun _ file => fileMapping before atUpper file
    by_cases zero : n = 0
    · exact previous dst (by simpa [StackGrowth.grow,zero] using atDst)
    obtain ⟨atNew,_⟩ := (privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.growSpace)
      vm start n m.permissions m.kind zero
    cases Option.some.inj (atDst.symm.trans atNew)
    exact merge (mapped before added) _ _
  · apply previous dst
    rwa [Cut.LowFloor.grow_peer v diff] at atDst

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadDestination
