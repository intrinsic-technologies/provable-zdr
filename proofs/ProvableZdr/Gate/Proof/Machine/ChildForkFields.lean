import ProvableZdr.Gate.Proof.Machine.ChildFork

/-! # The child fields after `fork`

`Forks.fork_run` gives the kernel an accepted `fork` leaves. Here the fields are carried across
it, with PID 1 the only task before. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Forks

theorem duplicate_executable (space : AddressSpace) (backing : BackingStore) :
    (space.duplicate backing).1.executable = space.executable := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn
    (motive := fun p : AddressSpace × BackingStore => p.1.executable = space.executable) _ _ rfl
    (fun state kept item _ => ?_)
  obtain ⟨child, store⟩ := state
  dsimp only [Id.run, pure, bind] at kept ⊢
  repeat' first
    | exact kept
    | split

theorem le_foldl_max (items : List Nat) (init : Nat) :
    init ≤ items.foldl max init ∧ ∀ a ∈ items, a ≤ items.foldl max init := by
  induction items generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ mem => by cases mem⟩
  | cons x xs ih =>
    obtain ⟨base, each⟩ := ih (max init x)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) base, fun a mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_trans (Nat.le_max_right _ _) base
    · exact each a later

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem table_below (k : KernelData) (id : FileTableId) (t : FileTable)
    (found : k.fileTable? id = some t) :
    id.val ≤ (k.fileTables.toList.map (·.1.val)).foldl max 0 := by
  have mem : (id, t) ∈ k.fileTables.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using found)
  exact (le_foldl_max _ 0).2 _ (List.mem_map.mpr ⟨(id, t), mem, rfl⟩)

theorem le_foldl_max_spaces {β : Type} (items : List (AddressSpaceId × β)) (init : Nat) :
    init ≤ items.foldl (fun n x => max n x.1.val) init ∧
      ∀ x ∈ items, x.1.val ≤ items.foldl (fun n x => max n x.1.val) init := by
  induction items generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ mem => by cases mem⟩
  | cons y ys ih =>
    obtain ⟨base, each⟩ := ih (max init y.1.val)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) base, fun x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_trans (Nat.le_max_right _ _) base
    · exact each x later

/-- An address space that exists has an identifier below the one `fork` and `execve` pick. -/
theorem space_below (k : KernelData) (id : AddressSpaceId) (space : AddressSpace)
    (found : k.space? id = some space) :
    id.val ≤ k.spaces.foldl (fun n id _ => max n id.val) 0 := by
  have mem : (id, space) ∈ k.spaces.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using found)
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact (le_foldl_max_spaces _ 0).2 _ mem

/-- The default-delivery facts across an accepted `fork` by PID 1: PID 1's task is as it was and
the new group has the caller's dispositions. -/
theorem ready {k u : KernelData} {task child : Task} {proc group : Process}
    {parent : AddressSpace} {files : FileTable} {n : Nat}
    (made : Made k u task proc parent files n child group) (ready : Files.DeliveryReady k)
    (found : k.task? pid1 = some task) (procOf : k.process? task.process = some proc) :
    Files.DeliveryReady u := by
  have other : (⟨n⟩ : Tid) ≠ pid1 := by
    intro eq
    have same := congrArg Tid.val eq
    have fresh := made.fresh
    change n = 1 at same
    omega
  refine ⟨made.host ▸ ready.root, ?_, ?_⟩
  · rw [made.pid1_map Task.process (fun _ => rfl)]
    exact ready.init
  · intro pid p got sig
    simp only [KernelData.process?, made.groups, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at got
    split at got
    · obtain rfl : group = p := Option.some.inj got
      simpa only [Process.action, made.actions] using ready.actions _ proc procOf sig
    · exact ready.actions pid p
        (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- The fields after an accepted `fork` by PID 1, the only task: the new task has no saved entry,
holds close-on-exec copies of PID 1's descriptors under a table of its own, and runs PID 1's
executable. -/
theorem fields {s : KernelState} {u : KernelData} {task child : Task} {proc group : Process}
    {parent : AddressSpace} {files : FileTable} {n : Nat}
    (made : Made s.external u task proc parent files n child group)
    (cur : s.external.current = some pid1) (gate : ChildGateCalls s) (fds : ChildFdTables s) (rseq : NoRseq s)
    (ready : Files.DeliveryReady s.external)
    (only : ∀ tid t, s.external.task? tid = some t → tid = pid1)
    (found : s.external.task? pid1 = some task)
    (procOf : s.external.process? task.process = some proc)
    (spaceOf : s.external.space? task.space = some parent)
    (tableOf : s.external.fileTable? task.fileTable = some files)
    (copies : ∀ fd file, descriptorFile? s pid1 fd = some file → ChildCopyTarget fd file) :
    Fields s u := by
  have other : (⟨n⟩ : Tid) ≠ pid1 := by
    intro eq
    have same := congrArg Tid.val eq
    have fresh := made.fresh
    change n = 1 at same
    omega
  -- PID 1 called: its row is settled (`forkSettled` clears `PF_NPROC_EXCEEDED`, keeping every
  -- field used below).
  have initTask : u.task? pid1 = some (forkSettled task) := by
    simp [made.task?_eq cur, other, found]
  have newTask : u.task? ⟨n⟩ = some child := made.task?_new
  have childOnly : ∀ tid t, tid ≠ pid1 → u.task? tid = some t → tid = ⟨n⟩ ∧ t = child := by
    intro tid t ne got
    rw [made.task?_eq cur] at got
    split at got
    · rename_i eq
      exact ⟨eq.symm, (Option.some.inj got).symm⟩
    · split at got
      · rename_i eq
        exact (ne eq.symm).elim
      · exact (ne (only tid t got)).elim
  have tableAt (id : FileTableId) : u.fileTable? id =
      if compare child.fileTable id = .eq then some files.copy else s.external.fileTable? id := by
    simp only [KernelData.fileTable?, made.tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
  have apart : child.fileTable ≠ task.fileTable := by
    intro eq
    have below := table_below s.external task.fileTable files tableOf
    have above := made.table
    rw [eq] at above
    omega
  have initTable : u.fileTable? task.fileTable = some files := by
    rw [tableAt, if_neg (fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq))]
    exact tableOf
  have newTable : u.fileTable? child.fileTable = some files.copy := by
    rw [tableAt, if_pos Std.ReflCmp.compare_self]
  have files' (id : OpenFileId) : u.openFiles.openFiles.get? id =
      s.external.openFiles.openFiles.get? id := by rw [made.files]
  obtain ⟨saved, parked⟩ := made.parked
  have initClass : ∀ t, u.task? pid1 = some t →
      childExecutable { s with external := u } pid1 = some 3 := by
    intro t got
    obtain rfl : forkSettled task = t := Option.some.inj (initTask.symm.trans got)
    have kept : u.space? task.space = some parent := by
      simp only [KernelData.space?, made.spaces, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert]
      rw [if_neg]
      · simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using spaceOf
      · intro eq
        have below := space_below s.external task.space parent spaceOf
        have above := made.space
        rw [Std.LawfulEqCmp.eq_of_compare eq] at above
        omega
    have was := gate.init task found
    simp only [childExecutable, found, Option.bind_some, spaceOf] at was
    simp only [childExecutable, initTask, forkSettled, Option.bind_some, kept]
    exact was
  refine ⟨⟨?_, ?_, initClass, by rw [made.execs]; exact gate.noExec⟩, ⟨?_, ?_, ?_, ?_⟩, ?_,
    ⟨made.host ▸ ready.root, ?_, ?_⟩⟩
  · intro tid ne ref _
    obtain ⟨_, got, pending⟩ := pendingSyscall_lookup ref
    obtain ⟨_, same⟩ := childOnly tid _ ne got
    rw [same, parked] at pending
    cases pending
  · intro tid t entry ne got waits _
    obtain ⟨_, same⟩ := childOnly tid t ne got
    rw [same, parked] at waits
    rcases waits with ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
  · intro t table fd entry got tabled slot opened
    obtain rfl : forkSettled task = t := Option.some.inj (initTask.symm.trans got)
    obtain rfl : files = table := Option.some.inj (initTable.symm.trans tabled)
    exact fds.parent task files fd entry found tableOf slot (files' _ ▸ opened)
  · intro tid t table fd entry file ne got _ tabled slot opened
    obtain ⟨_, same⟩ := childOnly tid t ne got
    subst same
    obtain rfl : files.copy = table := Option.some.inj (newTable.symm.trans tabled)
    have slot' : files.descriptors.get? fd = some entry := slot
    have opened' : s.external.openFiles.openFiles.get? entry.openFileId = some file :=
      files' _ ▸ opened
    have closes : entry.closeOnExec = true :=
      fds.parent task files fd entry found tableOf slot' (by rw [opened']; rfl)
    refine ⟨fun keep => (by rw [closes] at keep; cases keep), fun _ => copies fd file ?_⟩
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨task, found, files, tableOf, entry, slot', opened'⟩
  · intro tid fd file ne engine held
    exfalso
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨t, got, _⟩ := held
    obtain ⟨rfl, rfl⟩ := childOnly tid t ne got
    have dup : u.space? t.space = some (parent.duplicate s.external.backing).1 := by
      simp only [KernelData.space?, made.spaces, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert_self]
    apply gate.notEngine
    simp only [childExecutable, newTask, Option.bind_some, dup, duplicate_executable] at engine
    simp only [childExecutable, found, Option.bind_some, spaceOf]
    exact engine
  · intro tid t init ne got initGot
    obtain ⟨_, same⟩ := childOnly tid t ne got
    obtain rfl : forkSettled task = init := Option.some.inj (initTask.symm.trans initGot)
    rw [same]
    exact apart
  · intro tid t got
    rw [made.task?_eq cur] at got
    split at got
    · obtain rfl : child = t := Option.some.inj got
      rw [made.rseq]
      exact rseq pid1 task found
    · split at got
      · obtain ⟨v, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact rseq tid v was
      · exact rseq tid t got
  · rw [made.pid1_map Task.process (fun _ => rfl)]
    exact ready.init
  · intro pid p got sig
    simp only [KernelData.process?, made.groups, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at got
    split at got
    · obtain rfl : group = p := Option.some.inj got
      simpa only [Process.action, made.actions] using ready.actions _ proc procOf sig
    · exact ready.actions pid p
        (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

end Forks

end ProvableZdr.Gate.Proof
