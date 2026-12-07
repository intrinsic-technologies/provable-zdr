import ProvableZdr.Llama2c.ReadCheckpoint.CallbackSpace
import ProvableZdr.Llama2c.ReadCheckpoint.RefillDestination

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Memory.Regions
open LinuxUserPrelude (LoadedWith)

/-- Neither fresh anonymous pages nor the loader's private ELF segment
copies have a file-page origin. This also holds across overlapping segments. -/
private theorem freshImage (p : Loader.Executable) (input : Loader.Input) (launch : Loader.Launch)
    (ch : Loader.Choice) (inode : FileId) : UnmappedFile (Loader.image p input launch ch none).space inode := by
  let good (img : Loader.Image) := Basic.Space.RegionsOk img.space ∧ UnmappedFile img.space inode
  have map_ {img : Loader.Image} (h : good img) (base pages : Nat) (perm : AddressSpace.Permissions)
      (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (down : Bool)
      (plain : kind=.privateAnonymous ∨ kind=.elfImage) : good (Loader.mapFresh img base pages perm runs kind down) := by
    change Basic.Space.RegionsOk _ ∧ UnmappedFile _ _
    rw [mapFresh_space]
    refine ⟨⟨mapPages_regions_positive _ _ _ _ _ _ h.1.1 h.1.2 _,mapPages_regions_ordered _ _ _ _ _ _ h.1.1 h.1.2 _⟩,?_⟩
    intro x mp pg hit origin
    rw [mappingAt?_eq_mappings,mapPages_mapping _ _ _ _ _ _ _ h.1.1 h.1.2 down] at hit
    split at hit
    · cases Option.some.inj hit
      rcases plain with rfl|rfl <;> cases origin
    · exact h.2 x mp pg ((mappingAt?_eq_mappings ..).trans hit) origin
  have stack : good (stackImage p input launch ch) := by
    apply map_ (kind:=.privateAnonymous)
    · refine ⟨⟨by simp,List.Pairwise.nil⟩,?_⟩
      intro x mp pg hit
      change (none : Option AddressSpace.Mapping)=some mp at hit
      contradiction
    · exact .inl rfl
  have segment (img : Loader.Image) (seg : Loader.LoadSegment) (h : good img) : good (Loader.mapSegment p img seg) := by
    have file : good (Loader.mapFile p img seg) := by
      by_cases hit : Loader.pageStart seg.vaddr<seg.fileRegionEnd
      · simp only [Loader.mapFile,hit,↓reduceIte]
        exact map_ h _ _ _ _ _ _ (.inr rfl)
      · simpa only [Loader.mapFile,hit,↓reduceIte] using h
    unfold Loader.mapSegment Loader.mapBss
    split
    · exact map_ file _ _ _ _ _ _ (.inl rfl)
    · exact file
  have all (segs : List Loader.LoadSegment) (img : Loader.Image) (h : good img) :
      good (segs.foldl (fun acc seg => Loader.mapSegment p acc (seg.shift (Loader.bias p ch))) img) := by
    induction segs generalizing img with
    | nil => exact h
    | cons seg tl ih => exact ih _ (segment _ _ h)
  rw [image_eq_stack]
  exact (all p.loads _ stack).2

theorem UnmappedFile.atLaunch {initial tid input launch} (h : LoadedWith Spec.P Img.elfBytes input launch initial tid)
    (inode : FileId) : UnmappedFile (Memory.space initial.external) inode := by
  obtain ⟨p,ch,read,_,ok⟩ := h
  rw [load_ok_eq_build ok (elf_static read),Memory.space,Linux.build_currentSpace p input launch ch tid,
    Option.getD_some]
  exact freshImage p input launch ch inode

end ProvableZdr.Llama2c.ReadCheckpoint
