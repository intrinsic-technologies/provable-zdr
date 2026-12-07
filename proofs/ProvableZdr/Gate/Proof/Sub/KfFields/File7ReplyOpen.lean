import ProvableZdr.Gate.Proof.Sub.KfFields.File7ReplyWrite
import ProvableZdr.Gate.Proof.Files.OpenExecution
import ProvableZdr.Gate.Proof.Files.OpenReferences
import ProvableZdr.Gate.Proof.Files.Dispatch

/-! # `InodeAt` after an `open` reply

`inodeAt_open`: an open (2) reply, by any task and with any flags, keeps inode 7's contents row,
page layout and zero bytes past EOF. The handler is one `Open.effect` (`Files.open_run_effect`)
under stack growth and the driver sweep. Its edits:
* `createRegular` installs `.known 0 {}` at the created id, the empty file when that id is 7;
* truncation to 0 (`truncateFile`/`truncateFileContents`) leaves the backing as it is and gives
  `.known 0 {}`, or keeps the pages of a file whose size is already 0, all of whose bytes the old
  `InodeAt` makes zero;
* the following `syncFile` only fills holes with fresh zeroed pages (`allocate_hole` for inode 7,
  pages above every inode-7 page otherwise). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Files.WriteActions (FileProperty holdsAt Keeps KernelKeeps)

/-! ## Frames -/

/-- Inode 7's rows unchanged, and the backing only grown and unchanged below the old `nextPage`. -/
theorem inodeAt_kept {k u : KernelData} (old : InodeAt k)
    (metaEq : u.fileSystem.metadata.get? 7 = k.fileSystem.metadata.get? 7)
    (cont : u.fileSystem.contents.get? 7 = k.fileSystem.contents.get? 7)
    (grow : k.backing.nextPage ≤ u.backing.nextPage)
    (keep : ∀ p off, p < k.backing.nextPage → off < BackingStore.pageSize →
      u.backing.read p off = k.backing.read p off) : InodeAt u := by
  refine ⟨fun md found => ?_, fun size pages found => ?_⟩
  · rw [metaEq] at found
    show (u.fileSystem.contents.get? 7).isSome = true
    rw [cont]
    exact old.1 md found
  · rw [cont] at found
    obtain ⟨layout, zero⟩ := old.2 size pages found
    refine ⟨⟨fun cell => Nat.lt_of_lt_of_le (layout.allocated cell) grow, layout.unique⟩, ?_⟩
    intro q past
    cases cell : pages[q / BackingStore.pageSize]? with
    | none => exact VM.fileByte_of_hole _ cell
    | some p =>
      rw [VM.fileByte_of_page _ cell, keep p _ (layout.allocated cell) (Nat.mod_lt _ (by decide)),
        ← VM.fileByte_of_page _ cell]
      exact zero q past

theorem inodeAt_of_pageContents {k : KernelData} {size} (pc : PageContents k size) : InodeAt k := by
  obtain ⟨ps, present, layout, zero⟩ := pc
  refine ⟨fun _ _ => by rw [present]; rfl, fun size' pages found => ?_⟩
  rw [present] at found
  cases found
  exact ⟨layout, zero⟩

private theorem get_insert_ne {α} {m : Std.TreeMap Nat α compare} {file : Nat} (v : α) (ne : file ≠ 7) :
    (m.insert file v).get? 7 = m.get? 7 := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  simp [ne]

/-! ## Hole filling and file sync -/

theorem inodeAt_fill {k : KernelData} (old : InodeAt k) (file : FileId) (indices : List Nat) :
    InodeAt (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun v => InodeAt v) _ _ old
  intro v prior index _
  dsimp only
  split
  · rename_i size pages row
    split
    · exact prior
    · by_cases same : file = 7
      · subst same
        obtain ⟨layout, zero⟩ := prior.2 size pages row
        exact inodeAt_of_pageContents ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.File7ReplyCases
          ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply.allocate_hole) index layout zero)
      · refine inodeAt_kept prior rfl ?_ ?_ ?_
        · exact get_insert_ne _ same
        · exact Nat.le_succ _
        · intro p off lt inside
          exact VM.read_clearPages_outside _ _ _ _ _ inside (fun h => Nat.not_le_of_gt lt h.1)
  · exact prior

theorem inodeAt_sync {k : KernelData} (old : InodeAt k) (file : FileId) : InodeAt (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  · split <;> exact inodeAt_fill old file _

/-! ## Truncation to 0 -/

private theorem truncate_zero_backing (b : BackingStore) (c : FileContents) : (c.truncate b 0).1 = b := by
  unfold FileContents.truncate
  split
  · simp
  · split
    · rfl
    · simp

private theorem foldl_id {α β} (l : List β) (init : α) : l.foldl (fun a _ => a) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => exact ih init

private theorem truncate_zero_pages (b : BackingStore) (c : FileContents)
    (old : ∀ size pages, c = .known size pages →
      VM.FilePageLayout b pages ∧ ∀ q, size ≤ q → FileContents.byte pages b q = 0)
    (size pages) (found : (c.truncate b 0).2 = .known size pages) :
    VM.FilePageLayout b pages ∧ ∀ q, size ≤ q → FileContents.byte pages b q = 0 := by
  have empty : VM.FilePageLayout b {} ∧ ∀ q, 0 ≤ q → FileContents.byte {} b q = 0 :=
    ⟨⟨fun cell => by simp at cell, fun cell => by simp at cell⟩,
      fun q _ => VM.fileByte_of_hole _ (by simp)⟩
  cases c with
  | unknown sz =>
    simp [FileContents.truncate] at found
    obtain ⟨rfl, rfl⟩ := found
    exact empty
  | known oldSize ps =>
    unfold FileContents.truncate at found
    dsimp only at found
    split at found
    · rename_i le
      cases found
      obtain ⟨layout, zero⟩ := old oldSize _ rfl
      exact ⟨layout, fun q _ => zero q (by omega)⟩
    · simp at found
      obtain ⟨rfl, rfl⟩ := found
      have none : (BackingStore.pageSize - 1) / BackingStore.pageSize = 0 := by decide
      rw [none]
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.FileSystem.Operations `LinuxUser.keepPages))))
      simp only [Nat.not_lt_zero, ↓reduceIte, foldl_id]
      exact empty

theorem inodeAt_truncContents {k : KernelData} (old : InodeAt k) (file : FileId) :
    InodeAt (k.truncateFileContents file 0) := by
  unfold KernelData.truncateFileContents
  split
  · exact old
  · rename_i c hc
    apply inodeAt_sync
    by_cases same : file = 7
    · subst same
      refine ⟨fun _ _ => ?_, fun size pages found => ?_⟩
      · show ((k.fileSystem.contents.insert 7 _).get? 7).isSome = true
        simp [Std.TreeMap.get?_eq_getElem?]
      · change (k.fileSystem.contents.insert 7 _).get? 7 = _ at found
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at found
        have eq := truncate_zero_backing k.backing c
        show VM.FilePageLayout (c.truncate k.backing 0).1 pages ∧
          ∀ q, size ≤ q → FileContents.byte pages (c.truncate k.backing 0).1 q = 0
        rw [eq]
        exact truncate_zero_pages k.backing c (fun size pages row => old.2 size pages (row ▸ hc)) size pages
          (Option.some.inj found)
    · refine inodeAt_kept old rfl ?_ ?_ ?_
      · exact get_insert_ne _ same
      · exact Nat.le_of_eq (congrArg BackingStore.nextPage (truncate_zero_backing k.backing c)).symm
      · intro p off _ _
        show (c.truncate k.backing 0).1.read p off = _
        rw [truncate_zero_backing]

theorem inodeAt_truncFile {k : KernelData} (old : InodeAt k) (file : FileId) (cred) :
    InodeAt (k.truncateFile file 0 cred) := by
  unfold KernelData.truncateFile
  split
  · exact old
  · exact inodeAt_strip (inodeAt_truncContents old file) file cred

/-! ## Creation -/

theorem inodeAt_create {k : KernelData} (old : InodeAt k) (parent name md file) :
    InodeAt {k with fileSystem := k.fileSystem.createRegular parent name md file} := by
  refine ⟨(privconst% ProvableZdr.Gate.Contracts.Cleanup.InodeContents
    ProvableZdr.Gate.Proof.Cleanup.create_consistent) _ _ _ _ _ old.1, fun size pages found => ?_⟩
  change (k.fileSystem.contents.insert file (.known 0 {})).get? 7 = _ at found
  by_cases same : file = 7
  · subst same
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at found
    cases found
    exact ⟨⟨fun cell => by simp at cell, fun cell => by simp at cell⟩,
      fun q _ => VM.fileByte_of_hole _ (by simp)⟩
  · rw [get_insert_ne _ same] at found
    exact old.2 size pages found

/-! ## The effect -/

local macro "openedSource" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenReferences `ProvableZdr.Gate.Proof.Files.opened_source))

theorem open_effect_inodeAt {k rs req} (old : InodeAt k) (choice : Open.Choice k rs req) :
    InodeAt (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨rfl, _⟩ := openedSource got
    change InodeAt (if _ then next.truncateFile file 0 rs.credentials else next)
    split
    · exact inodeAt_truncFile old file rs.credentials
    · exact old
  | created => exact inodeAt_create old _ _ _ _
  | failed err reason =>
    cases reason <;> try exact old
    case createdAfterLookup => exact inodeAt_create old _ _ _ _
    case truncation state =>
      cases state
      · exact old
      · exact inodeAt_truncContents old _

/-! ## Stack growth, dispatch and the reply -/

private theorem retry {body : SysM (BitVec 64)}
    (one : ∀ {ctx next : Context} {out}, InodeAt ctx.kernel → body.run ctx = .ok (out,next) → InodeAt next.kernel)
    {ctx last : Context} {out} (old : InodeAt ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (out,last)) : InodeAt last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran
  generalize answersEq : ctx.answers = answers at ran
  rw [stateEq] at old
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (inodeAt_grow old _ _ _ _ _) _ ran
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact one (next := mid) old ok
    · contradiction

theorem handler_open {k : KernelData} {raw answers cpu result} (old : InodeAt k)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok result) : InodeAt result.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨_, last, space, post, body, _, sweep, eq⟩ := Files.dispatch_return which ran
  have mid : InodeAt last.kernel := retry (fun prior ok => by
      obtain ⟨rs, choice, _, actual, _⟩ := Files.open_run_effect ok
      rw [actual]
      exact open_effect_inodeAt prior choice) old body
  obtain ⟨_, fs, backing⟩ := Files.driver_frame sweep
  rw [eq]
  show InodeP post.kernel.fileSystem post.kernel.backing
  rw [fs, backing]
  exact mid

theorem inodeAt_open {h s u es answers tid}
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (nr : (Engine.syscallNumber call.entry.context).toNat = 2)
    (step : Engine.step P s (.reply answers) = .next u es) : InodeAt u.external := by
  have mi := src.machine
  have old : InodeAt s.external := by
    refine ⟨mi.file7.metadataContents, fun size pages found => ?_⟩
    have vm := mi.file7.vm size pages found
    exact ⟨vm.layout, vm.canonical⟩
  obtain ⟨current, row, phase⟩ := pendingSyscall_lookup call
  rcases reply_cases mi.seccomp step with ⟨none_, _⟩ | ⟨t, cur, cases⟩
  · rw [current] at none_; cases none_
  rw [current] at cur
  cases Option.some.inj cur
  rcases cases with ⟨call', r, pending', ran, done_⟩ | ⟨task, work, r, found, phase', _, _⟩ |
      ⟨task, r, found, phase', _, _⟩ | ⟨task, ctx, addr, r, found, phase', _, _⟩
  · rw [pending] at pending'
    cases Option.some.inj pending'
    have open2 : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq nr
    have handler := handler_open old (open2 ▸ ran)
    have store := KernelFrame.handler_storage_all mi call pending ran done_
    have fs : u.external.fileSystem = r.kernel.fileSystem := by
      have eq := congrArg KernelData.fileSystem store.fields
      exact eq
    show InodeP u.external.fileSystem u.external.backing
    rw [fs, store.backing]
    exact handler
  all_goals
    rw [row] at found
    cases Option.some.inj found
    rw [phase] at phase'
    cases phase'

end ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
