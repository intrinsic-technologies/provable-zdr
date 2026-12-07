import ProvableZdr.Llama2c.Launch.Basic
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.VM.LoadArgs
import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.Step.Growth.Kill
import LinuxUserProofs.Memory.Regions

/-! # Launch facts at the launch

Facts about `l.initial` alone, proved from `LaunchFor` on the gate pins (lean-x86,
lean-x86-proofs). They were proved on v4 against `Spec.Llama2c.L2LaunchFor`.  program
modules (`Setup`, `Mallocng`, `Foreign`) are not yet built on these pins, so the two
predicates are restated here with their v4 bodies:

- `LaunchState.Staged` is `ProvableZdr.Llama2c.MapWeights.Staged` (`Setup/Run/MapWeights/Fatal.lean`);
- `LaunchState.LowPages` is `Basic.LowPages` (`Setup/LowPages.lean`).

`LaunchState.Staged` reads `LaunchState.StagedKillAlone`, the field-for-field copy of lean-x86-proofs'
`LinuxUserProofs.VM.StagedKillAlone` (`VM/ExitStaged.lean`). That module imports
`VM.Timer`, which does not build on this pin.
Once V's port lands, each converts by its anonymous constructor.
-/

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c LinuxUserProofs.Memory.Regions

namespace LaunchState

/-- `LinuxUserProofs.VM.StagedKillAlone` (lean-x86-proofs), field for field. -/
structure StagedKillAlone (k : KernelData) (tid : Tid) (task : Task) (proc : LinuxUser.Process) : Prop where
  found : k.task? tid = some task
  group : k.process? task.process = some proc
  alone : k.tasks.toList = [(tid, task)]
  robust : task.robustHead = 0
  outsideInit : task.process ≠ .namespaceInit
  children : k.childrenOf tid = []
  modeled : proc.parentThread = none
  external : proc.externalParent.isSome = true
  notifying : k.notifyingChild = none
  zombies : NoExternalZombie k

/-- `ProvableZdr.Llama2c.MapWeights.Staged`: the launch's single task, its process with no group exit,
    and SIGSEGV's default action. -/
def Staged (k : KernelData) (tid : Tid) : Prop :=
  ∃ task proc, StagedKillAlone k tid task proc ∧ proc.groupExit=none ∧
    Engine.forcedHandler proc task Signal.SIGSEGV=none

/-- `Basic.LowPages`: every present page up to the ELF header page is a non-stack mapping,
    and the header page is mapped. -/
structure LowPages (sp : AddressSpace) : Prop where
  header : sp.mapping? 0x400≠none
  nonStack : ∀ page≤0x400, ∀ mp, sp.mapping? page=some mp → mp.growsDown=false

end LaunchState

/-! ## Staged -/

/-- Process IDs compare equal exactly when they are equal (private in lean-x86-proofs'
    `VM/ExitStaged.lean` and `VM/ExitGroup.lean`). -/
private theorem pidCompare_eq (a b : ProcessId) : compare a b = .eq ↔ a = b := by
  cases a; cases b
  simp only [compare, instOrdProcessId.ord, ProcessId.mk.injEq, Ordering.then_eq_eq, and_true]
  exact compareOfLessAndEq_eq_eq Nat.le_refl Nat.not_le

private local instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) where
  eq_of_compare equal := (pidCompare_eq _ _).mp equal

/-- After `execve` every signal's action is the default or ignored (`Linux.afterExec_handler`). -/
private theorem afterExecHandler (limits : ResourceLimits) (ignored : BitVec 64) (signal : Nat) :
    ((Process.afterExec limits ignored).action signal).handler = Signal.SIG_DFL ∨
      ((Process.afterExec limits ignored).action signal).handler = Signal.SIG_IGN := by
  unfold Process.action Process.afterExec
  generalize List.range' 1 Signal.NSIG = l
  suffices ∀ (m : Std.TreeMap Nat Signal.Action compare),
      (∀ s, (m.getD s {}).handler = Signal.SIG_DFL ∨ (m.getD s {}).handler = Signal.SIG_IGN) →
      ∀ s, ((l.foldl (fun actions signal =>
          if !Signal.unblockable signal && Signal.member ignored signal
          then actions.insert signal { handler := Signal.SIG_IGN } else actions) m).getD s {}).handler =
            Signal.SIG_DFL ∨
        ((l.foldl (fun actions signal =>
          if !Signal.unblockable signal && Signal.member ignored signal
          then actions.insert signal { handler := Signal.SIG_IGN } else actions) m).getD s {}).handler =
            Signal.SIG_IGN from
    this {} (fun s => by simp [Signal.SIG_DFL]) signal
  induction l with
  | nil => intro m hm; exact hm
  | cons x xs ih =>
    intro m hm
    simp only [List.foldl_cons]
    apply ih
    split
    · intro s
      rw [Std.TreeMap.getD_insert]
      split
      · exact Or.inr rfl
      · exact hm s
    · exact hm

/-- **Staged at the launch.** The child TID exceeds 1, so its process is not namespace init,
    and its parent is TGID 1 outside the model. -/
theorem stagedAtLaunchFor {s tid launch lim body sys user p}
    (h : LaunchFor Gate.engineElf s tid launch lim body sys user p) : LaunchState.Staged s.external tid := by
  obtain ⟨_,only,_,task,htask,_,_,_,_,hrobust⟩ := launchFile_task h.loaded
  have alone := only.toList htask
  have hzombie := NoExternalZombie.of_loadedWith h.loaded
  have big := h.child.1
  have parent := h.child.2.2
  obtain ⟨program,choice,_,_,hload⟩ := h.loaded
  obtain ⟨interpreter,hs⟩ := load_eq_build program input launch choice tid hload
  subst hs
  obtain ⟨u,found,_,_,hproc,_⟩ := build_task program input launch choice tid interpreter
  cases Option.some.inj (htask.symm.trans found)
  let group : Process := { Process.afterExec launch.keptLimits launch.inherited.ignoredSignals with
    externalParent := launch.inherited.parentTgid.map .pid, childSubreaper := launch.inherited.childSubreaper
    unkillableCleared := launch.inherited.unkillableCleared && tid.toProcessId == ProcessId.namespaceInit }
  have hgroup : (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external.process?
      tid.toProcessId = some group := by
    simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install, Machine.initialState,
      KernelData.setTask, KernelData.process?, group]
  refine ⟨task,group,⟨htask,?_,alone,hrobust,?_,?_,rfl,?_,?_,hzombie⟩,rfl,?_⟩
  · rw [hproc]; exact hgroup
  · rw [hproc]
    intro e
    have := congrArg ProcessId.val e
    simp [Tid.toProcessId, ProcessId.namespaceInit] at this
    omega
  · simp only [KernelData.childrenOf]
    have : (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external.processes =
        (∅ : Std.TreeMap ProcessId Process compare).insert tid.toProcessId group := by
      simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install, Machine.initialState,
        KernelData.setTask, group]
    rw [this, List.filterMap_eq_nil_iff]
    rintro ⟨pid, child⟩ mem
    have get := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    rw [Std.TreeMap.getElem?_insert] at get
    split at get
    · cases get; simp [group, Process.afterExec]
    · simp at get
  · simp [group, parent]
  · simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install, Machine.initialState,
      KernelData.setTask]
  · apply forcedHandler_of_disposition
    exact afterExecHandler launch.keptLimits launch.inherited.ignoredSignals Signal.SIGSEGV

theorem stagedAtLaunch (l : Launch) : LaunchState.Staged l.initial.external l.tid := stagedAtLaunchFor l.ok

/-! ## LowPages -/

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

/-- The engine's four PT_LOAD headers (`LaunchForeign.Segments` for the same bytes). -/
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

private theorem alignedLower (n : Nat) : n-4095 ≤ pageStart n := by
  change n-4095 ≤ n/4096*4096
  omega

set_option maxRecDepth 4096 in
/-- The loader's initial stack lies above the ELF header page (B4's `stackAboveImageHeader`). -/
private theorem stackAboveHeader {p : Executable} {launch : Loader.Launch} {choice : Choice}
    (possible : choice.Possible p) (ok : Loader.failure p input launch choice none = none) :
    0x400 < (layout p input launch choice).bottom / pageSize := by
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
  change 0x400 < l.bottom / 4096
  rw [form]
  have := alignedLower l.stackPointer; have := alignedLower l.low
  simp only [stackExpand] at *
  omega

/-- What the loader's fold keeps: well-formed regions and no low stack. -/
private def Good (img : Loader.Image) : Prop :=
  ((∀ e ∈ img.space.regions.toList, 0<e.2.pageCount) ∧
    img.space.regions.toList.Pairwise (fun a b => a.1+a.2.pageCount ≤ b.1)) ∧
  ∀ page≤0x400, ∀ mp, img.space.mapping? page=some mp → mp.growsDown=false

private theorem goodFresh {img : Loader.Image} (h : Good img) (base pages : Nat) (perm : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (down : Bool)
    (safe : down=false ∨ 0x400<base/pageSize) :
    Good (mapFresh img base pages perm runs kind down) ∧
      (img.space.mapping? 0x400≠none → (mapFresh img base pages perm runs kind down).space.mapping? 0x400≠none) ∧
      (base/pageSize ≤ 0x400 → 0x400 < base/pageSize+pages →
        (mapFresh img base pages perm runs kind down).space.mapping? 0x400≠none) := by
  have at_ (page : Nat) := mapPages_mapping img.space (base/pageSize) img.backing.nextPage pages perm kind page
    h.1.1 h.1.2 down
  unfold Good
  rw [mapFresh_space]
  refine ⟨⟨⟨mapPages_regions_positive _ _ _ _ _ _ h.1.1 h.1.2 _,mapPages_regions_ordered _ _ _ _ _ _ h.1.1 h.1.2 _⟩,?_⟩,?_,?_⟩
  · intro page low mp hit
    rw [←get?_mappings,at_] at hit
    split at hit
    · rename_i inside
      cases Option.some.inj hit
      exact safe.resolve_right (fun high => (Nat.not_lt_of_ge (Nat.le_trans inside.1 low)) high)
    · exact h.2 page low mp ((get?_mappings ..).symm.trans hit)
  · intro was nil
    rw [←get?_mappings,at_] at nil
    split at nil
    · contradiction
    · exact was ((get?_mappings ..).symm.trans nil)
  · intro lo hi nil
    rw [←get?_mappings,at_,ite_eq_left ⟨lo,hi⟩] at nil
    contradiction

private theorem goodFresh₁ {img : Loader.Image} (h : Good img) (base pages : Nat) (perm : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (down : Bool)
    (safe : down=false ∨ 0x400<base/pageSize) : Good (mapFresh img base pages perm runs kind down) :=
  (goodFresh h base pages perm runs kind down safe).1

private theorem goodSegment {p : Executable} {img : Loader.Image} (seg : LoadSegment) (h : Good img) :
    Good (mapSegment p img seg) ∧
      (img.space.mapping? 0x400≠none → (mapSegment p img seg).space.mapping? 0x400≠none) := by
  have file : Good (mapFile p img seg) ∧
      (img.space.mapping? 0x400≠none → (mapFile p img seg).space.mapping? 0x400≠none) := by
    rw [mapFile_eq]
    split
    · obtain ⟨g,keep,_⟩ := goodFresh h _ _ _ _ .elfImage false (.inl rfl)
      exact ⟨g,keep⟩
    · exact ⟨h,id⟩
  unfold mapSegment mapBss
  split
  · obtain ⟨g,keep,_⟩ := goodFresh file.1 _ _ _ _ .privateAnonymous false (.inl rfl)
    exact ⟨g,fun was => keep (file.2 was)⟩
  · exact file

private theorem goodFold (p : Executable) (bias : Nat) (segs : List LoadSegment) (img : Loader.Image) (h : Good img) :
    Good (segs.foldl (fun acc seg => mapSegment p acc (seg.shift bias)) img) ∧
      (img.space.mapping? 0x400≠none →
        (segs.foldl (fun acc seg => mapSegment p acc (seg.shift bias)) img).space.mapping? 0x400≠none) := by
  induction segs generalizing img with
  | nil => exact ⟨h,id⟩
  | cons seg tl ih =>
    obtain ⟨g,keep⟩ := goodSegment (p:=p) (seg.shift bias) h
    obtain ⟨g',keep'⟩ := ih _ g
    exact ⟨g',fun was => keep' (keep was)⟩

/-- The header segment maps page 0x400. -/
private theorem headerMapped (p : Executable) {img : Loader.Image} (h : Good img) :
    (mapSegment p img (header.shift 0)).space.mapping? 0x400≠none := by
  have file : (mapFile p img (header.shift 0)).space.mapping? 0x400≠none := by
    rw [mapFile_eq,ite_eq_left (by decide)]
    exact (goodFresh h _ _ _ _ .elfImage false (.inl rfl)).2.2 (by decide) (by decide)
  unfold mapSegment mapBss
  rw [ite_eq_right (by decide)]
  exact file

private theorem imageLowPages (p : Executable) (launch : Loader.Launch) (ch : Choice)
    (read : readExecutable Gate.engineElf=.ok p) (possible : ch.Possible p) (ok : Loader.failure p input launch ch none=none) :
    LaunchState.LowPages (Loader.image p input launch ch none).space := by
  obtain ⟨ty,loads⟩ := parsed read
  have bias := bias_eq_zero (program:=p) (by rw [ty]; decide) ch
  have stack : Good (stackImage p input launch ch) := by
    apply goodFresh₁ (kind:=.privateAnonymous)
    · refine ⟨⟨by simp,List.Pairwise.nil⟩,?_⟩
      intro page _ mp hit
      change (none : Option AddressSpace.Mapping)=some mp at hit
      contradiction
    · exact .inr (stackAboveHeader possible ok)
  rw [image_eq_stack,loads,bias]
  simp only [sections,List.foldl_cons]
  have first := goodSegment (p:=p) (header.shift 0) stack
  have rest := goodFold p 0 [textSeg,ro,rwSeg] _ first.1
  simp only [List.foldl_cons,List.foldl_nil] at rest
  exact ⟨rest.2 (headerMapped p stack),rest.1.2⟩

/-- **LowPages at the launch**, for every loader choice. -/
theorem lowPagesAtLaunchFor {s tid launch lim body sys user p}
    (h : LaunchFor Gate.engineElf s tid launch lim body sys user p) :
    LaunchState.LowPages (LinuxUserProofs.Memory.space s.external) := by
  obtain ⟨program,ch,read,possible,success⟩ := h.loaded
  have static := engineStatic read
  rw [load_ok_eq_build success static]
  obtain ⟨task,found,_,space,_⟩ := build_task program input launch ch tid none
  have sp : LinuxUserProofs.Memory.space (Loader.build Machine.Profile.platform program input launch ch tid none).external =
      (Loader.image program input launch ch none).space := by
    simp only [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,build_current,Option.bind_some,
      found,space,build_space,Option.getD_some]
  rw [sp]
  exact imageLowPages program launch ch read possible (load_ok success static).1

theorem lowPagesAtLaunch (l : Launch) : LaunchState.LowPages (LinuxUserProofs.Memory.space l.initial.external) :=
  lowPagesAtLaunchFor l.ok

end ProvableZdr.Llama2c.Composition
