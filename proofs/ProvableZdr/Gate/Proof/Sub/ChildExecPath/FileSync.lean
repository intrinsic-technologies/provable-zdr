import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentCopies

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- Gate text, BSS and the stack have no file-backed VMAs. The property
refers to the region table, so it also covers a temporarily absent PTE. -/
def NoFileRegions (sp : AddressSpace) : Prop :=
  ∀ p r, sp.regions.get? p = some r → r.kind.filePage? = none

def ChildRegions (s : KernelState) (tid : Tid) : Prop :=
  ∀ t, s.external.task? tid = some t → ∀ sp, s.external.space? t.space = some sp → NoFileRegions sp

theorem regions_at_fork {h s w u es answers tid args} (inv : Invariant installed h s w)
    (mi : MachineInv s) (valid : ParentBssValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) : ChildRegions u tid := by
  obtain ⟨parent,sp,child,row,vm,born,space,_,_⟩ := fork_storage_rows inv mi step seen above
  rw [valid.pid1Space _ row] at vm
  intro t found copy hit p r entry
  cases Option.some.inj (born.symm.trans found)
  cases Option.some.inj (space.symm.trans hit)
  rw [(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Duplicate ProvableZdr.Gate.Proof.KernelFrame.ForkCopy.duplicate_regions),
    Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at entry
  obtain ⟨old,present,rfl⟩ := Option.map_eq_some_iff.mp entry
  exact valid.noFileRegions sp vm p old present

private theorem map_identity (pages : Std.TreeMap Nat AddressSpace.Page) :
    pages.map (fun _ d => d) = pages := by
  have raw (t : Std.DTreeMap.Internal.Impl Nat (fun _ => AddressSpace.Page)) :
      t.map (fun _ d => d) = t := by
    induction t with
    | leaf => rfl
    | inner sz k v l r left right => simp only [Std.DTreeMap.Internal.Impl.map,left,right]
  obtain ⟨⟨tree,wf⟩⟩ := pages
  change Std.TreeMap.mk (Std.DTreeMap.mk (tree.map (fun _ d => d)) _) = Std.TreeMap.mk (Std.DTreeMap.mk tree _)
  simp only [Std.TreeMap.mk.injEq,Std.DTreeMap.mk.injEq]
  exact raw tree

private theorem map_fixed (sp : AddressSpace) (f : Nat → AddressSpace.Page → AddressSpace.Page)
    (same : ∀ i d, f i d = d) : {sp with pages := sp.pages.map f} = sp := by
  rw [show f = (fun _ d => d) from funext (fun i => funext (same i)),map_identity]

/-- File synchronization leaves the whole forked address space intact, even
when another address space maps the file being synchronized. -/
theorem sync_private_space {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    (old : k.space? id = some sp) (private_ : NoFileRegions sp) (file : FileId) :
    (k.syncFile file).space? id = some sp := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  · generalize fill : k.fillHoles file _ = mid
    have vm : mid.space? id = some sp := by
      subst mid
      simpa only [KernelData.space?,(BssStep.fillHoles_meta k file _).1] using old
    cases cell : mid.fileSystem.contents.get? file with
    | none => exact vm
    | some contents =>
      cases contents with
      | unknown => exact vm
      | known size pages =>
        simp only [KernelData.space?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,
          show mid.spaces[id]? = some sp from vm,Option.map_some,Option.some.injEq]
        apply map_fixed
        intro q d
        cases hit : sp.mapping? q with
        | none => rfl
        | some m =>
          have kind := ParentBssValid.mapping_noFile private_ hit
          cases mode : m.kind <;> simp [mode,AddressSpace.BackingKind.filePage?] at kind ⊢

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
