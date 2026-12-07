import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.Cut.LowGrowth

/-! # `MachineCuts.lowPagesClear` from a history invariant

`gateByte s a = none` on `[0x1000, 0x3000)` is not inductive by itself: a region whose page entry
has no backing yet reads as `none` and becomes readable after a fault. The invariant carried here is
stronger: PID 1's address space has no page entry for the virtual pages `1 ≤ p < lowTop`, the pages
below the first ELF segment (`LowAbsent`). It holds at boot (`boot_low_absent`) and every accepted
decision keeps it (`LowStep`), so it holds on every invariant state (`low_absent`, by induction on
the history with `MachineInv` on the archive's sources), and it gives `lowPagesClear`. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs

/-- PID 1's address space has no page entry for the virtual pages `1 ≤ p < lowTop`. -/
def LowAbsent (k : KernelData) : Prop :=
  ∀ t sp, k.task? pid1 = some t → k.space? t.space = some sp →
    ∀ p, 1 ≤ p → p < lowTop → sp.pages[p]? = none

/-- A kernel transition that keeps `LowAbsent`. -/
def LowStep (k u : KernelData) : Prop := LowAbsent k → LowAbsent u

namespace LowStep

/-- Keeping PID 1's space selector and the address-space table keeps `LowAbsent`. -/
theorem of_tables {k u : KernelData}
    (tasks : ∀ t, u.task? pid1 = some t → ∃ old, k.task? pid1 = some old ∧ old.space = t.space)
    (spaces : u.spaces = k.spaces) : LowStep k u := by
  intro old t sp found vm p lo hi
  obtain ⟨o, was, same⟩ := tasks t found
  have vm' : k.space? o.space = some sp := by
    rw [same]
    simpa [KernelData.space?, spaces] using vm
  exact old o sp was vm' p lo hi

/-- A task edit that keeps each task's space selector keeps PID 1's. -/
theorem tasks_modifyTask (k : KernelData) (tid : Tid) {f : Task → Task}
    (keep : ∀ t, (f t).space = t.space) :
    ∀ t, (k.modifyTask tid f).task? pid1 = some t → ∃ old, k.task? pid1 = some old ∧ old.space = t.space := by
  intro t now
  change (k.tasks.modify tid f).get? pid1 = some t at now
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at now
  split at now
  · rename_i eq
    have eq' : tid = pid1 := Std.LawfulEqCmp.eq_of_compare eq
    subst eq'
    cases was : k.tasks[pid1]? with
    | none => rw [was] at now; cases now
    | some o =>
      rw [was] at now
      cases now
      exact ⟨o, by change k.tasks.get? pid1 = some o; rw [Std.TreeMap.get?_eq_getElem?]; exact was,
        (keep o).symm⟩
  · exact ⟨t, by change k.tasks.get? pid1 = some t; rw [Std.TreeMap.get?_eq_getElem?]; exact now, rfl⟩

/-- Setting an existing page entry adds no page entry. -/
theorem spaces_setPage (k : KernelData) (slot : AddressSpaceId) (page : Nat) (d : AddressSpace.Page) :
    ∀ id sp, (k.modifySpace slot (·.setPage page d)).space? id = some sp → ∃ sp0, k.space? id = some sp0 ∧
      ∀ p : Nat, sp0.pages[p]? = none → sp.pages[p]? = none := by
  intro id sp vm
  change (k.spaces.modify slot (·.setPage page d)).get? id = some sp at vm
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at vm
  split at vm
  · rename_i eq
    have eq' : slot = id := Std.LawfulEqCmp.eq_of_compare eq
    subst eq'
    cases was : k.spaces[slot]? with
    | none => rw [was] at vm; cases vm
    | some o =>
      rw [was] at vm
      cases vm
      refine ⟨o, by change k.spaces.get? slot = some o; rw [Std.TreeMap.get?_eq_getElem?]; exact was, ?_⟩
      intro p none_
      simp only [AddressSpace.setPage, Std.TreeMap.getElem?_modify]
      split <;> simp [none_]
      rename_i e
      have same := Std.LawfulEqCmp.eq_of_compare e
      subst same
      intro mem
      rw [Std.TreeMap.mem_iff_isSome_getElem?, none_] at mem
      cases mem
  · exact ⟨sp, by change k.spaces.get? id = some sp; rw [Std.TreeMap.get?_eq_getElem?]; exact vm,
      fun _ h => h⟩

end LowStep

/-- `LowAbsent` gives `MachineCuts.lowPagesClear`. -/
theorem LowAbsent.gateByte {s : KernelState} (low : LowAbsent s.external) :
    ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte s a = none := by
  intro a lo hi
  cases found : s.external.task? pid1 with
  | none => simp [Control.gateByte, found, bind, Option.bind]
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [Control.gateByte, found, vm, bind, Option.bind]
    | some sp =>
      have page := low t sp found vm (a / 4096) (by omega) (by simp only [lowTop]; omega)
      have absent : sp.mappingAt? a = none := by
        simp [AddressSpace.mappingAt?, AddressSpace.mapping?, Std.TreeMap.get?_eq_getElem?,
          BackingStore.pageSize, page]
      simp [Control.gateByte, found, vm, AddressSpace.readByte?, AddressSpace.resolve, absent,
        bind, Option.bind]

/-! ## Boot -/

/-- Copy of `boot_image_low_pages` for the pages below the first segment. -/
theorem boot_image_low_absent {input launch choice}
    (possible : Choice.Possible choice Qemu.image)
    (accepted : Loader.failure Qemu.image input launch choice = none)
    (p : Nat) (small : p < lowTop) :
    (Loader.image Qemu.image input launch choice).space.pages[p]? = none := by
  let first : LoadSegment := ⟨5, 0x1000, 0x100000, 0x1ce9f, 0x1ce9f, 4096⟩
  have apart := (VM.segments_of_failure accepted first List.mem_cons_self).2
  rw [VM.bias_eq_zero (by decide : Qemu.image.type ≠ ET_DYN)] at apart
  have above : 0x100000 < choice.stackTop := by
    have range := possible.stackRange
    have large : (stackRandomPages + 2)*pageSize + 0x100000 < taskSize := by decide
    omega
  have starts : (first.shift 0).pages.1 = 0x100000 := by decide
  have «ends» : 0x100000 < (first.shift 0).pages.2 := by decide
  rw [starts] at apart
  have upper : p < (layout Qemu.image input launch choice).bottom / pageSize := by
    change ¬ (_ ∧ 0x100000 < choice.stackTop ∧ _) at apart
    change p < _ / 4096
    simp only [lowTop] at small
    omega
  have low : ∀ seg ∈ Qemu.image.loads, 0x100000 ≤ pageStart seg.vaddr := by decide +kernel
  rw [VM.image_eq_stack]
  have keep := VM.foldl_page_eq Qemu.image Qemu.image.loads (VM.stackImage Qemu.image input launch choice) p
  rw [← Qemu.foldl_unshifted choice] at keep
  rw [keep]
  · unfold VM.stackImage
    rw [VM.mapFresh_page_eq _ _ _ _ _ _ _ _ (Or.inl upper)]
    rfl
  · intro seg mem
    refine ⟨(VM.segments_of_failure accepted seg mem).1, Or.inl ?_⟩
    show p * 4096 < pageStart seg.vaddr
    have := low seg mem
    simp only [lowTop] at small
    omega

/-- Copy of `BootLowPages.loaded_low_pages` (private there) at the page-entry level. -/
private theorem loaded_low_absent {input launch choice s}
    (possible : Choice.Possible choice Qemu.image)
    (loaded : (Loader.load P Qemu.image input launch choice pid1).toOption = some s) :
    LowAbsent s.external := by
  cases ran : Loader.load P Qemu.image input launch choice pid1 with
  | error err => simp [ran,Except.toOption] at loaded
  | ok u =>
    obtain rfl : u = s := by simpa [ran,Except.toOption] using loaded
    obtain ⟨accepted,rfl⟩ := VM.load_ok ran Qemu.image_static
    obtain ⟨t0,found0,_,sid,_⟩ := VM.build_task Qemu.image input launch choice pid1 none
    intro t sp found vm p _ hi
    cases Option.some.inj (found0.symm.trans found)
    rw [sid, VM.build_space] at vm
    cases Option.some.inj vm
    exact boot_image_low_absent possible accepted p hi

theorem boot_low_absent {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : LowAbsent s.external := by
  obtain ⟨_,_,_,image,read,possible⟩ := ok
  rw [Qemu.read_image] at read
  cases Except.ok.inj read
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  have ran := LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded)
  exact loaded_low_absent possible (by rw [ran]; rfl)

/-! ## Instructions -/

/-! ### The image floor through an instruction

A stack growth needs more than `LowAbsent`: the least mapped page above the fault must not be
PID 1's first ELF page. `ImageFloor` (that page's mapping does not grow down) holds on every
invariant state (`imageFloor_of_layout`) and through an instruction's kernel edits
(`LowFloor.run_edits`), and with `LowAbsent` it puts every growth of PID 1's stack above `lowTop`
(`floor_start`). -/

/-- PID 1's first ELF page has a mapping that does not grow down. -/
def ImageFloor (k : KernelData) : Prop :=
  ∀ t sp, k.task? pid1 = some t → k.space? t.space = some sp → FloorAt sp lowTop

/-- `LowAbsent` with the image floor. -/
def LowFloor (k : KernelData) : Prop := LowAbsent k ∧ ImageFloor k

/-- The image floor on every invariant state: the loader's first segment page, kept by
`ImageLayout`. -/
theorem imageFloor_of_layout {h s} (layout : Control.ImageLayout h s) : ImageFloor s.external := by
  intro t sp found vm
  obtain ⟨arg, config, choice, cur, _, cur0, _, same⟩ := layout.source
  rw [layout.taskSpace t found, cur0] at vm
  cases vm
  have member : LowGrowth.firstSegment ∈ Qemu.image.loads := List.mem_cons_self
  have maps := (same LowGrowth.firstSegment member 0 (by decide)).1
  obtain ⟨m, mapped, down⟩ := LowGrowth.image_floor arg config choice
  exact ⟨m, by simpa [AddressSpace.mappingAt?, LowGrowth.firstSegment, lowTop,
    BackingStore.pageSize] using maps.trans mapped, down⟩

namespace LowFloor

/-- Keeping PID 1's space selector, and in every space the absent page entries and the floor,
keeps `LowFloor`. -/
theorem of_frame {k u : KernelData}
    (tasks : ∀ t, u.task? pid1 = some t → ∃ old, k.task? pid1 = some old ∧ old.space = t.space)
    (spaces : ∀ id sp, u.space? id = some sp → ∃ sp0, k.space? id = some sp0 ∧
      (∀ p : Nat, sp0.pages[p]? = none → sp.pages[p]? = none) ∧
      (FloorAt sp0 lowTop → FloorAt sp lowTop))
    (old : LowFloor k) : LowFloor u := by
  constructor
  · intro t sp found vm p lo hi
    obtain ⟨o, was, same⟩ := tasks t found
    obtain ⟨sp0, vm0, keep, _⟩ := spaces _ sp vm
    exact keep p (old.1 o sp0 was (by rw [same]; exact vm0) p lo hi)
  · intro t sp found vm
    obtain ⟨o, was, same⟩ := tasks t found
    obtain ⟨sp0, vm0, _, keep⟩ := spaces _ sp vm
    exact keep (old.2 o sp0 was (by rw [same]; exact vm0))

theorem spaces_eq {k u : KernelData} (eq : u.spaces = k.spaces) :
    ∀ id sp, u.space? id = some sp → ∃ sp0, k.space? id = some sp0 ∧
      (∀ p : Nat, sp0.pages[p]? = none → sp.pages[p]? = none) ∧
      (FloorAt sp0 lowTop → FloorAt sp lowTop) :=
  fun _ sp vm => ⟨sp, by simpa [KernelData.space?, eq] using vm, fun _ h => h, id⟩

theorem of_tables {k u : KernelData}
    (tasks : ∀ t, u.task? pid1 = some t → ∃ old, k.task? pid1 = some old ∧ old.space = t.space)
    (spaces : u.spaces = k.spaces) (old : LowFloor k) : LowFloor u :=
  of_frame tasks (spaces_eq spaces) old

/-- Setting a task to one with the same space selector keeps PID 1's. -/
theorem setTask_tasks {k : KernelData} {tid : Tid} {old new : Task}
    (found : k.task? tid = some old) (same : new.space = old.space) :
    ∀ t, (k.setTask tid new).task? pid1 = some t → ∃ o, k.task? pid1 = some o ∧ o.space = t.space := by
  intro t now
  rw [task?_setTask] at now
  by_cases eq : tid = pid1
  · subst eq
    simp only [ite_true] at now
    cases now
    exact ⟨old, found, same.symm⟩
  · simp only [eq, ite_false] at now
    exact ⟨t, now, rfl⟩

theorem tasks_trans {a b c : KernelData}
    (ab : ∀ t, b.task? pid1 = some t → ∃ old, a.task? pid1 = some old ∧ old.space = t.space)
    (bc : ∀ t, c.task? pid1 = some t → ∃ old, b.task? pid1 = some old ∧ old.space = t.space) :
    ∀ t, c.task? pid1 = some t → ∃ old, a.task? pid1 = some old ∧ old.space = t.space := by
  intro t now
  obtain ⟨m, mid, same⟩ := bc t now
  obtain ⟨o, was, same'⟩ := ab m mid
  exact ⟨o, was, same'.trans same⟩

/-- A copy-on-write repair rewrites one existing page entry. -/
theorem repair {k u : KernelData} {tid trap} (repaired : Attempt.repairWrite? k tid trap = some u)
    (old : LowFloor k) : LowFloor u := by
  unfold Attempt.repairWrite? at repaired
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
  obtain ⟨_, _, t, _, m, _, _, _, after, copied, rfl⟩ := repaired
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨spA, _, ⟨mp, b1⟩, _, rfl⟩ := copied
  refine of_frame (k := k) (tasks_trans (a := k) (fun t now => ⟨t, now, rfl⟩)
    (LowStep.tasks_modifyTask _ _ (fun _ => rfl))) ?_ old
  intro id sp vm
  obtain ⟨sp0, vm0, keep⟩ := LowStep.spaces_setPage _ _ _ _ id sp vm
  refine ⟨sp0, vm0, keep, fun floor => ?_⟩
  change k.spaces.get? id = some sp0 at vm0
  rw [Std.TreeMap.get?_eq_getElem?] at vm0
  by_cases same : t.space = id
  · subst same
    simp only [KernelData.modifyTask, KernelData.modifySpace, KernelData.space?,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self, vm0, Option.map_some,
      Option.some.injEq] at vm
    subst vm
    exact LowGrowth.setPage_floor _ _ floor
  · simp only [KernelData.modifyTask, KernelData.modifySpace, KernelData.space?,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify, Nat.compare_eq_eq] at vm
    rw [if_neg (fun e => same (Std.LawfulEqCmp.eq_of_compare e)), vm0] at vm
    cases vm
    exact floor

/-- A stack growth in another space leaves this one. -/
theorem grow_peer (k : KernelData) {sid other : AddressSpaceId} (diff : sid ≠ other)
    (start count : Nat) (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow k sid start count perm kind).space? other = k.space? other := by
  unfold StackGrowth.grow
  split
  · rfl
  · simp [KernelData.mapFreshPages, KernelData.allocateZeroed, KernelData.allocate,
      BackingStore.allocate, KernelData.modifySpace, KernelData.space?,
      Std.TreeMap.getElem?_modify, diff]

/-- With no page entry on `[1, lowTop)` and a floor at `lowTop`, a stack growth starts above
`lowTop`: the least mapped page above a lower fault is at most `lowTop`, so it is `lowTop`, which
does not grow down. -/
theorem floor_start {k : KernelData} {sid : AddressSpaceId} {sp : AddressSpace}
    {limits : ResourceLimits} {addr start count : Nat} {perm : AddressSpace.Permissions}
    {kind : AddressSpace.BackingKind} (found : k.space? sid = some sp)
    (low : ∀ p, 1 ≤ p → p < lowTop → sp.pages[p]? = none) (floor : FloorAt sp lowTop)
    (grows : StackGrowth.outcome k sid limits addr = .grows start count perm kind) :
    lowTop < start := by
  unfold StackGrowth.outcome at grows
  simp only [found] at grows
  cases hcont : sp.mappings.contains (addr / BackingStore.pageSize) with
  | true => simp [hcont] at grows
  | false =>
    simp only [hcont, Bool.false_eq_true, ↓reduceIte] at grows
    cases hgt : sp.mappings.getEntryGT? (addr / BackingStore.pageSize) with
    | none => simp [hgt] at grows
    | some pair =>
      rcases pair with ⟨stackStart, stack⟩
      simp only [hgt] at grows
      cases hdown : stack.growsDown with
      | false => simp [hdown] at grows
      | true =>
        simp only [hdown, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at grows
        split at grows
        · cases grows
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := StackGrowth.Outcome.grows.inj grows
          obtain ⟨hmapAt, hlt, hleast⟩ := (VM.entryGT_iff sp.mappings _ stackStart stack).mp hgt
          rw [LinuxUserProofs.Memory.getElem?_mappings] at hmapAt
          obtain ⟨m, mapped, mdown⟩ := floor
          have mm : sp.mappings[lowTop]? = some m := by
            rw [LinuxUserProofs.Memory.getElem?_mappings]; exact mapped
          apply Nat.lt_of_not_le
          intro le
          rcases Nat.lt_or_eq_of_le le with lt | eq
          · rcases Nat.lt_or_eq_of_le (hleast lowTop m mm lt) with below | same
            · unfold AddressSpace.mapping? at hmapAt
              simp only [Std.TreeMap.get?_eq_getElem?, Option.bind_eq_bind,
                Option.bind_eq_some_iff] at hmapAt
              obtain ⟨d, entry, _⟩ := hmapAt
              rw [low stackStart (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)) below] at entry
              cases entry
            · subst same
              rw [mapped] at hmapAt
              cases hmapAt
              rw [mdown] at hdown
              cases hdown
          · rw [Std.TreeMap.contains_eq_isSome_getElem?, eq, mm] at hcont
            cases hcont

/-- A stack growth that Linux grants (`StackGrowth.outcome … = .grows …`) keeps `LowFloor`: in
PID 1's space it starts above `lowTop` and keeps the mapping below its start; another space's
growth leaves PID 1's. -/
theorem grow_outcome {k : KernelData} {sid : AddressSpaceId} {limits : ResourceLimits}
    {addr start count : Nat} {perm : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (outcome : StackGrowth.outcome k sid limits addr = .grows start count perm kind)
    (old : LowFloor k) : LowFloor (StackGrowth.grow k sid start count perm kind) := by
  have gtasks : (StackGrowth.grow k sid start count perm kind).task? pid1 = k.task? pid1 := by
    unfold StackGrowth.grow; split <;> rfl
  suffices all : ∀ t sp, k.task? pid1 = some t →
      (StackGrowth.grow k sid start count perm kind).space? t.space = some sp →
      (∀ p, 1 ≤ p → p < lowTop → sp.pages[p]? = none) ∧ FloorAt sp lowTop by
    constructor
    · intro t sp found vm
      rw [gtasks] at found
      exact (all t sp found vm).1
    · intro t sp found vm
      rw [gtasks] at found
      exact (all t sp found vm).2
  intro t sp found vm
  by_cases same : sid = t.space
  · rw [← same] at vm
    cases hsp : k.space? sid with
    | none =>
      unfold StackGrowth.outcome at outcome
      simp [hsp] at outcome
    | some sp0 =>
      have low0 := old.1 t sp0 found (by rw [← same]; exact hsp)
      have floor0 := old.2 t sp0 found (by rw [← same]; exact hsp)
      have above := floor_start hsp low0 floor0 outcome
      obtain ⟨grown, hg, pages⟩ := VM.stackGrowth_pages k sid sp0 hsp start count perm kind
      rw [hg] at vm
      cases vm
      obtain ⟨grown', hg', kept⟩ :=
        LowGrowth.grow_mapping_below k sid sp0 hsp start count perm kind above
      rw [hg] at hg'
      cases hg'
      refine ⟨fun p lo hi => ?_, ?_⟩
      · rw [pages]
        unfold AddressSpace.mapPages
        by_cases hc : count = 0
        · rw [VM.mapRegion_zero _ _ _ _ hc]
          exact low0 p lo hi
        · rw [VM.mapRegion_pages _ _ _ _ hc, if_neg (fun h => absurd h.1 (by omega))]
          exact low0 p lo hi
      · obtain ⟨m, mapped, down⟩ := floor0
        exact ⟨m, kept.trans mapped, down⟩
  · rw [grow_peer k same] at vm
    exact ⟨old.1 t sp found vm, old.2 t sp found vm⟩

/-- A stack growth repair of an instruction keeps `LowFloor`. -/
theorem growth {k u : KernelData} {tid trap fails}
    (grown : Attempt.growStack? k tid trap fails = some u) (old : LowFloor k) : LowFloor u := by
  obtain ⟨_, _, task, start, count, perm, kind, _, outcome, rfl⟩ := growStack?_eq_some grown
  exact of_tables (LowStep.tasks_modifyTask _ tid (f := fun t => {t with phase := .user})
    (fun _ => rfl)) rfl (grow_outcome outcome old)

/-- A peer group exit only edits tasks' phases and signals, process records, pending execs and the
CPU selection. -/
theorem groupExit {k : KernelData} {pid proc} (status : ExitStatus) (members : List (Tid × Task))
    (old : LowFloor k) : LowFloor (VM.startGroupExitMembers k pid proc status members) := by
  let Q (v : KernelData) : Prop :=
    ∀ t, v.task? pid1 = some t → ∃ old, k.task? pid1 = some old ∧ old.space = t.space
  have modify (v : KernelData) (id : Tid) (f : Task → Task) (keep : ∀ t, (f t).space = t.space)
      (prior : Q v) : Q (v.modifyTask id f) :=
    tasks_trans prior (LowStep.tasks_modifyTask v id keep)
  have tasks : Q (VM.startGroupExitMembers k pid proc status members) := by
    unfold VM.startGroupExitMembers
    change Q (List.foldl _ _ members)
    apply List.foldlRecOn (motive := Q)
    · intro t now
      exact ⟨t, now, rfl⟩
    · rintro v prior ⟨id, task⟩ _
      have next := Procs.retarget_invariant Q
        (fun v id prior => modify v id _ (fun _ => rfl) prior) v id task (~~~task.blockedSignals) prior
      unfold Syscalls.Exit.beginThread
      simp only [Id.run]
      split
      · exact prior
      · repeat' split
        all_goals dsimp only [pure]
        all_goals first
          | exact modify _ id _ (fun _ => rfl) next
          | exact fun t now => modify _ id _ (fun _ => rfl) next t now
  exact of_tables tasks (KernelFrame.Stored.groupExit k pid proc status members).spaces old

/-- Every kernel edit of an instruction keeps `LowFloor`. -/
theorem run_edits {k u : KernelData} (edits : KernelFrame.RunEdits k u) (old : LowFloor k) :
    LowFloor u := by
  induction edits with
  | @generated k0 u0 frame =>
    obtain ⟨b, eq | ⟨tid, t, trap, _, found, _, eq⟩⟩ := frame.changes
    · subst eq
      exact of_tables (fun t now => ⟨t, now, rfl⟩) rfl old
    · subst eq
      have mid : LowFloor {k0 with backing := b} := of_tables (fun t now => ⟨t, now, rfl⟩) rfl old
      exact of_tables (setTask_tasks found rfl) rfl mid
  | repair repaired => exact repair repaired old
  | growth grown => exact growth grown old
  | syscall caller entry => exact of_tables (setTask_tasks (TaskAt.lookup caller.toTaskAt) rfl) rfl old
  | groupExit signal found child => exact groupExit _ _ old
  | trans _ _ a b => exact b (a old)

end LowFloor

/-- An instruction keeps `LowAbsent` from a state with the image floor. -/
theorem LowStep.run_edits {k u : KernelData} (edits : KernelFrame.RunEdits k u)
    (floor : ImageFloor k) : LowStep k u :=
  fun low => (LowFloor.run_edits edits ⟨low, floor⟩).1

end ProvableZdr.Gate.Proof.Cut
