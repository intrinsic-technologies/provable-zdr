import ProvableZdr.Llama2c.Main.StartupLegs.Launch
import LinuxUserProofs.VM.LoadStack
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.Memory.Regions

/-! # Mappings at the launch: no null page, no file pages

The loader maps the stack and the bss as private anonymous memory and the four ELF segments as
`.elfImage` pages, all at or above page `0x400`. So page 0 is unmapped at launch, and no mapping
at launch names a file page. -/

namespace ProvableZdr.Llama2c.Composition.Concrete

open LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c LinuxUserProofs.Memory.Regions

namespace LaunchMappings

private def header : LoadSegment := ⟨4,0,0x400000,0x190,0x190,4096⟩
private def textSeg : LoadSegment := ⟨5,0x1000,0x401000,0x11056,0x11056,4096⟩
private def ro : LoadSegment := ⟨4,0x13000,0x413000,0x2de8,0x2de8,4096⟩
private def rwSeg : LoadSegment := ⟨6,0x15fa0,0x416fa0,0x378,0x1220,4096⟩
private def sections := [header,textSeg,ro,rwSeg]
private def fields (s : LoadSegment) := (s.flags,s.offset,s.vaddr,s.filesz,s.memsz,s.align)

private def headers (elf : Prelude.Bytes.Chunked) : Bool :=
  match readExecutable elf with
  | .error _ => false
  | .ok p => p.type==2 && p.loads.map fields==sections.map fields

private theorem checked : headers Gate.engineElf=true := by decide +kernel

/-- The engine's four PT_LOAD headers (as `LaunchFacts.parsed`). -/
private theorem parsed {p : Executable} (read : readExecutable Gate.engineElf=.ok p) :
    p.type=2 ∧ p.loads=sections := by
  have hd := checked
  unfold headers at hd; rw [read] at hd
  simp only [Bool.and_eq_true,beq_iff_eq] at hd
  refine ⟨hd.1,?_⟩
  have inj {x y : LoadSegment} (h : fields x=fields y) : x=y := by
    cases x; cases y; simp only [fields,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h; rfl
  have allLists (xs ys : List LoadSegment) (eq : xs.map fields=ys.map fields) : xs=ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons a l ih =>
      cases ys with
      | nil => contradiction
      | cons b r =>
        simp only [List.map_cons,List.cons.injEq] at eq
        rw [inj eq.1,ih r eq.2]
  exact allLists _ _ hd.2

/-- What the loader's fold keeps: well-formed regions, no null page, and no file page. -/
private def Good (img : Loader.Image) : Prop :=
  ((∀ e ∈ img.space.regions.toList, 0<e.2.pageCount) ∧
    img.space.regions.toList.Pairwise (fun a b => a.1+a.2.pageCount ≤ b.1)) ∧
  img.space.mapping? 0 = none ∧
  ∀ page mp, img.space.mapping? page = some mp → mp.kind.filePage? = none

private theorem goodFresh {img : Loader.Image} (h : Good img) (base pages : Nat) (perm : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (down : Bool)
    (above : 1 ≤ base/pageSize) (plain : kind = .elfImage ∨ kind = .privateAnonymous) :
    Good (mapFresh img base pages perm runs kind down) := by
  have at_ (page : Nat) := mapPages_mapping img.space (base/pageSize) img.backing.nextPage pages perm kind page
    h.1.1 h.1.2 down
  unfold Good
  rw [mapFresh_space]
  refine ⟨⟨mapPages_regions_positive _ _ _ _ _ _ h.1.1 h.1.2 _,mapPages_regions_ordered _ _ _ _ _ _ h.1.1 h.1.2 _⟩,?_,?_⟩
  · rw [←get?_mappings,at_]
    split
    · rename_i inside; omega
    · exact (get?_mappings ..).trans h.2.1
  · intro page mp hit
    rw [←get?_mappings,at_] at hit
    split at hit
    · cases Option.some.inj hit
      rcases plain with rfl | rfl <;> rfl
    · exact h.2.2 page mp ((get?_mappings ..).symm.trans hit)

private theorem goodSegment {p : Executable} {img : Loader.Image} (seg : LoadSegment) (h : Good img)
    (start : 1 ≤ pageStart seg.vaddr / pageSize) (fileEnd : 1 ≤ seg.fileRegionEnd / pageSize) :
    Good (mapSegment p img seg) := by
  have file : Good (mapFile p img seg) := by
    rw [mapFile_eq]
    split
    · exact goodFresh h _ _ _ _ .elfImage false start (.inl rfl)
    · exact h
  unfold mapSegment mapBss
  split
  · exact goodFresh file _ _ _ _ .privateAnonymous false fileEnd (.inr rfl)
  · exact file

private theorem alignedLower (n : Nat) : n-4095 ≤ pageStart n := by
  change n-4095 ≤ n/4096*4096
  omega

set_option maxRecDepth 4096 in
/-- The loader's initial stack lies above the ELF header page (as `LaunchFacts.stackAboveHeader`). -/
private theorem stackAbove {p : Executable} {launch : Loader.Launch} {choice : Choice}
    (possible : choice.Possible p) (ok : Loader.failure p input launch choice none = none) :
    1 ≤ (layout p input launch choice).bottom / pageSize := by
  let l := layout p input launch choice
  have near := layout_stackPointer_lower p input launch choice possible ok
  have below := layout_stackPointer_le_low p input launch choice
  have rand := possible.stackRange
  change 140737488351232-choice.stackTop ≤ (4194303+2)*4096 at rand
  change choice.stackTop-13000000 ≤ l.stackPointer at near
  change l.stackPointer ≤ l.low at below
  have mask := Nat.min_le_right (launch.execStackLimit / pageSize * pageSize)
    (choice.stackTop-pageStart l.low+stackExpand)
  change _ ≤ choice.stackTop-pageStart l.low+131072 at mask
  have form : l.bottom = min (min (choice.stackTop-min (launch.execStackLimit/pageSize*pageSize)
    (choice.stackTop-pageStart l.low+stackExpand)) (pageStart l.low)) (pageStart l.stackPointer) := rfl
  change 1 ≤ l.bottom / 4096
  rw [form]
  have := alignedLower l.stackPointer; have := alignedLower l.low
  simp only [stackExpand] at *
  omega

private theorem imageGood (p : Executable) (launch : Loader.Launch) (ch : Choice)
    (read : readExecutable Gate.engineElf=.ok p) (possible : ch.Possible p) (ok : Loader.failure p input launch ch none=none) :
    Good (Loader.image p input launch ch none) := by
  obtain ⟨ty,loads⟩ := parsed read
  have bias := bias_eq_zero (program:=p) (by rw [ty]; decide) ch
  have stack : Good (stackImage p input launch ch) := by
    apply goodFresh (kind:=.privateAnonymous)
    · refine ⟨⟨by simp,List.Pairwise.nil⟩,rfl,?_⟩
      intro page mp hit
      change (none : Option AddressSpace.Mapping)=some mp at hit
      contradiction
    · exact stackAbove possible ok
    · exact .inr rfl
  have image := image_eq_stack p input launch ch
  simp only at image
  unfold Good at stack ⊢
  rw [image]
  change Good (List.foldl _ _ _)
  rw [loads,bias]
  simp only [sections,List.foldl_cons,List.foldl_nil]
  refine goodSegment _ (goodSegment _ (goodSegment _ (goodSegment _ stack ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;> decide

end LaunchMappings

open LaunchMappings in
private theorem launchGood (l : Launch) :
    (LinuxUserProofs.Memory.space l.initial.external).mapping? 0 = none ∧
      ∀ page mp, (LinuxUserProofs.Memory.space l.initial.external).mapping? page = some mp →
        mp.kind.filePage? = none := by
  obtain ⟨program,ch,read,possible,success⟩ := l.ok.loaded
  -- The engine has no `PT_INTERP`, so the loader opens no interpreter.
  have static := engineStatic read
  rw [load_ok_eq_build success static]
  obtain ⟨task,found,_,space,_⟩ := build_task program input l.launch ch l.tid none
  have sp : LinuxUserProofs.Memory.space
      (Loader.build Machine.Profile.platform program input l.launch ch l.tid none).external =
      (Loader.image program input l.launch ch none).space := by
    simp only [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,build_current,
      Option.bind_some,found,space,build_space,Option.getD_some]
  rw [sp]
  exact (imageGood program l.launch ch read possible (load_ok success static).1).2

/-- **The null page is unmapped at launch.** -/
theorem nullUnmappedAtLaunch (l : Launch) :
    (LinuxUserProofs.Memory.space l.initial.external).mappingAt? 0 = none :=
  (launchGood l).1

/-- **No mapping at launch names a file page.** -/
theorem noFilePagesAtLaunch (l : Launch) :
    ∀ x mp pg, (LinuxUserProofs.Memory.space l.initial.external).mappingAt? x = some mp →
      mp.kind.filePage? = some pg → False := by
  intro x mp pg hit file
  have none_ := (launchGood l).2 _ mp hit
  rw [none_] at file
  cases file

end ProvableZdr.Llama2c.Composition.Concrete
