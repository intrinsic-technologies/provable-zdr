import ProvableZdr.Llama2c.Basic.PageZeroLaunch
import ProvableZdr.Llama2c.BuildTokenizer.ZeroMapping

namespace ProvableZdr.Llama2c.BuildTokenizer.VectorNull
open X86 X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (LoadedWith)
open LinuxUserProofs.Memory.Regions

private theorem imageLowPages (p : Executable) (input : Input) (launch : Loader.Launch) (ch : Choice)
    (possible : ch.Possible p) (ok : Loader.failure p input launch ch none=none) :
    ∀ page≤0x400, ∀ mp, (Loader.image p input launch ch none).space.mapping? page=some mp → mp.growsDown=false := by
  let good (img : Loader.Image) := Basic.Space.RegionsOk img.space ∧
    ∀ page≤0x400, ∀ mp, img.space.mapping? page=some mp → mp.growsDown=false
  have map_ {img : Loader.Image} (h : good img) (base pages : Nat) (perm : AddressSpace.Permissions)
      (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (down : Bool)
      (safe : down=false ∨ 0x400<base/pageSize) : good (mapFresh img base pages perm runs kind down) := by
    change Basic.Space.RegionsOk _ ∧ _
    rw [mapFresh_space]
    refine ⟨⟨mapPages_regions_positive _ _ _ _ _ _ h.1.1 h.1.2 _,mapPages_regions_ordered _ _ _ _ _ _ h.1.1 h.1.2 _⟩,?_⟩
    intro page low mp hit
    rw [←get?_mappings,mapPages_mapping _ _ _ _ _ _ _ h.1.1 h.1.2 down] at hit
    split at hit
    · rename_i inside
      cases Option.some.inj hit
      exact safe.resolve_right (fun high => (Nat.not_lt_of_ge (Nat.le_trans inside.1 low)) high)
    · exact h.2 page low mp ((get?_mappings ..).symm.trans hit)
  have stack : good (stackImage p input launch ch) := by
    apply map_ (kind:=.privateAnonymous)
    · refine ⟨⟨by simp,List.Pairwise.nil⟩,?_⟩
      intro page _ mp hit
      change (none : Option AddressSpace.Mapping)=some mp at hit
      contradiction
    · exact .inr (Basic.stackAboveImageHeader possible ok)
  have segment (img : Loader.Image) (seg : LoadSegment) (h : good img) : good (mapSegment p img seg) := by
    have file : good (mapFile p img seg) := by
      by_cases hit : pageStart seg.vaddr<seg.fileRegionEnd
      · simp only [mapFile,hit,↓reduceIte]
        exact map_ h _ _ _ _ _ _ (.inl rfl)
      · simpa only [mapFile,hit,↓reduceIte] using h
    unfold mapSegment mapBss
    split
    · exact map_ file _ _ _ _ _ _ (.inl rfl)
    · exact file
  have all (segs : List LoadSegment) (img : Loader.Image) (h : good img) :
      good (segs.foldl (fun acc seg => mapSegment p acc (seg.shift (bias p ch))) img) := by
    induction segs generalizing img with
    | nil => exact h
    | cons seg tl ih => exact ih _ (segment _ _ h)
  rw [image_eq_stack]
  exact (all p.loads _ stack).2

theorem LowPages.atLaunch {s : KernelState} {tid input launch}
    (loaded : LoadedWith Spec.P Img.elfBytes input launch s tid) : LowPages (Memory.space s.external) := by
  have mapped := Launch.Foreign.staticMapped loaded ((0x400000,0x190) : Range) (by decide)
  refine ⟨mapped.2 0 (by decide),?_⟩
  obtain ⟨p,ch,read,possible,success⟩ := loaded
  have static := Launch.Foreign.imgStatic read
  rw [load_ok_eq_build success static,Memory.space,Linux.build_currentSpace,Option.getD_some]
  exact imageLowPages p input launch ch possible (load_ok success static).1

end ProvableZdr.Llama2c.BuildTokenizer.VectorNull
