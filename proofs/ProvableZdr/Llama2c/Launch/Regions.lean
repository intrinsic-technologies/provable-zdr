import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Llama2c.Launch.Regions
open LinuxUser LinuxUser.Loader LinuxUserProofs.VM

/-- ELF segment copies and the initial stack use these two kinds. Splitting
either kind into a fragment preserves its kind at every page offset. -/
def Kind (k : AddressSpace.BackingKind) : Prop := k = .elfImage ∨ k = .privateAnonymous

def Regions (sp : AddressSpace) : Prop :=
  ∀ {i : Nat} {r : AddressSpace.Region}, sp.regions[i]? = some r → Kind r.kind

private theorem fragment {r part : AddressSpace.Region} {first start count i : Nat}
    (kind : Kind r.kind) (h : (i,part) ∈ r.outside first start count) : Kind part.kind := by
  by_cases separate : first+r.pageCount ≤ start ∨ start+count ≤ first
  · simp [AddressSpace.Region.outside,separate] at h
    exact h.2 ▸ kind
  · simp [AddressSpace.Region.outside,separate] at h
    rcases h with l | r'
    all_goals
      first | rw [l.2.2] | rw [r'.2.2]
      change Kind (r.kind.advance _)
      rcases kind with k | k <;> rw [k] <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem fresh {img : Loader.Image} (old : Regions img.space) (start pages : Nat)
    (perm : AddressSpace.Permissions) (runs : List (Nat × List UInt8)) (k : AddressSpace.BackingKind)
    (down : Bool) (kind : Kind k) : Regions (mapFresh img start pages perm runs k down).space := by
  rw [mapFresh_space]
  intro i r found
  unfold AddressSpace.mapPages at found
  by_cases z : pages = 0
  · rw [mapRegion_zero _ _ _ _ z] at found
    exact old found
  · rw [mapRegion_regions _ _ _ _ z,Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact kind
    · rcases getElem?_foldl_insert _ _ found with member | absent
      · obtain ⟨⟨_,_⟩,oldEntry,part⟩ := List.mem_flatMap.mp member
        exact fragment (old (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp oldEntry)) part
      · simp at absent

theorem image (p : Executable) (input : Input) (launch : Launch) (choice : Choice)
    (interpreter : Option Interpreter) :
    Regions (Loader.image p input launch choice interpreter).space := by
  have stack : Regions (stackImage p input launch choice).space :=
    fresh (by intro _ _ h; exact nomatch h) _ _ _ _ _ _ (.inr rfl)
  have segment (q : Executable) (img : Loader.Image) (seg : LoadSegment) (old : Regions img.space) :
      Regions (mapSegment q img seg).space := by
    have file : Regions (mapFile q img seg).space := by
      rw [mapFile_eq]
      split
      · exact fresh old _ _ _ _ _ _ (.inl rfl)
      · exact old
    unfold mapSegment mapBss
    split
    · intro i r found
      exact fresh (img := mapFile q img seg) @file _ _ _ _ _ _ (.inr rfl) found
    · exact @file
  have fold (q : Executable) (offset : Nat) (ss : List LoadSegment) (img : Loader.Image)
      (old : Regions img.space) :
      Regions (ss.foldl (fun a s => mapSegment q a (s.shift offset)) img).space := by
    induction ss generalizing img with
    | nil => exact old
    | cons s ss ih => exact ih _ (segment _ _ _ old)
  have main : Regions (p.loads.foldl (fun a s => mapSegment p a (s.shift (bias p choice)))
      (stackImage p input launch choice)).space := fold p _ p.loads _ stack
  intro i r found
  cases interpreter with
  | none => exact main found
  | some ip => exact fold ip.elf (choice.interpreterBias.getD 0) ip.elf.loads _ main found

end ProvableZdr.Llama2c.Launch.Regions
