import ProvableZdr.Gate.Proof.Machine.KernelFrame.Retain
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReleaseWalk
import ProvableZdr.Gate.Proof.Machine.ProcessReleaseFile
import LinuxUserProofs.VM.Close
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Released

/-- A release can erase spaces. Every surviving space is its original space, with the same
pages and mapping kinds. Every space held by a live task survives at its original address. -/
structure ReleasedSpaces (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks
  groups : u.processes = k.processes
  host : u.hostFacts = k.hostFacts
  fs : u.fileSystem = k.fileSystem
  origin : ∀ id sp, u.space? id = some sp → k.space? id = some sp
  held : ∀ tid t, k.task? tid = some t → t.holdsResources = true → u.space? t.space = k.space? t.space

namespace ReleasedSpaces
theorem same {k u : KernelData} (tasks : u.tasks = k.tasks := by rfl)
    (groups : u.processes = k.processes := by rfl) (host : u.hostFacts = k.hostFacts := by rfl)
    (fs : u.fileSystem = k.fileSystem := by rfl) (spaces : u.spaces = k.spaces := by rfl) : ReleasedSpaces k u :=
  ⟨tasks, groups, host, fs, fun _ _ row => by simpa only [KernelData.space?, spaces] using row,
    fun _ _ _ _ => by simp only [KernelData.space?, spaces]⟩

theorem trans {k v u} (a : ReleasedSpaces k v) (b : ReleasedSpaces v u) : ReleasedSpaces k u :=
  ⟨b.tasks.trans a.tasks, b.groups.trans a.groups, b.host.trans a.host, b.fs.trans a.fs,
    fun id sp row => a.origin id sp (b.origin id sp row),
    fun id t found live => (b.held id t (by simpa only [KernelData.task?, a.tasks] using found) live).trans
      (a.held id t found live)⟩

end ReleasedSpaces

/-- Every backing byte still named by a file or a resident mapping survives cleanup. -/
def ReleasedBytes (k u : KernelData) : Prop :=
  ∀ pb, ReferencedPage u pb → ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off

private theorem ReleasedBytes.next {k v u : KernelData} (old : ReleasedBytes k v)
    (fs : u.fileSystem = v.fileSystem) (origin : ∀ id sp, u.space? id = some sp → v.space? id = some sp)
    (read : ReleasedBytes v u) : ReleasedBytes k u :=
  fun pb used off bound => (read pb used off bound).trans (old pb (used.of_origin fs origin) off bound)

private structure ReleaseState (k u : KernelData) : Prop where
  spaces : ReleasedSpaces k u
  free : VM.NoKvm u
  socks : OnlyVsockSockets u
  bytes : ReleasedBytes k u

/-- Closing one open file changes device and file-description rows. The process file
system, task rows and all mapped storage survive the native release. -/
structure FileReleaseStorage (k u : KernelData) : Prop where
  fs : u.fileSystem = k.fileSystem
  tasks : u.tasks = k.tasks
  spaces : u.spaces = k.spaces
  backing : u.backing = k.backing
  free : VM.NoKvm u
  sockets : OnlyVsockSockets u

theorem release_file_pure (k : KernelData) (file : OpenFileId) (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) : FileReleaseStorage k (k.releaseOpenFile file) := by
  have tasks := (Quiet.releaseOpenFile_quiet k file).tasks
  have sock := (Files.release_file_survivors k file).protocols sockets
  have rest : (k.releaseOpenFile file).fileSystem = k.fileSystem ∧
      (k.releaseOpenFile file).spaces = k.spaces ∧ (k.releaseOpenFile file).backing = k.backing ∧
      VM.NoKvm (k.releaseOpenFile file) := by
    rw [KernelData.releaseOpenFile_eq]
    split
    · exact ⟨rfl, rfl, rfl, free⟩
    · have kept := VM.releasedFileResources_kept free file
      split
      · exact ⟨kept.fileSystem, kept.spaces, kept.backing, ⟨kept.noKvm.files, kept.noKvm.vms⟩⟩
      all_goals exact ⟨kept.fileSystem, kept.spaces, kept.backing, kept.noKvm⟩
  exact ⟨rest.1, tasks, rest.2.1, rest.2.2.1, rest.2.2.2, sock⟩

theorem release_file_storage {k u : KernelData} {file es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileE file = .ok (u, es)) : FileReleaseStorage k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ran
  exact release_file_pure k file free sockets

theorem release_checked_storage {k u : KernelData} {file es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u, es)) : FileReleaseStorage k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact release_file_pure k file free sockets

private theorem releaseFilePure {base k : KernelData} (file : OpenFileId) (h : ReleaseState base k) :
    ReleaseState base (k.releaseOpenFile file) := by
  have kept := release_file_pure k file h.free h.socks
  have quiet := Quiet.releaseOpenFile_quiet k file
  have rows := ReleasedSpaces.same kept.tasks quiet.processes quiet.host kept.fs kept.spaces
  exact ⟨h.spaces.trans rows, kept.free, kept.sockets,
    h.bytes.next kept.fs rows.origin (fun _ _ _ _ => by rw [kept.backing])⟩

private theorem releaseFile {base k u : KernelData} {file es} (h : ReleaseState base k)
    (ran : k.releaseOpenFileE file = .ok (u, es)) : ReleaseState base u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ran
  exact releaseFilePure file h

private theorem releaseChecked {base k u : KernelData} {file es} (h : ReleaseState base k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u, es)) : ReleaseState base u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact releaseFilePure file h

theorem release_file_devices {k u : KernelData} {fd es}
    (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileE fd = .ok (u, es)) : VM.NoKvm u ∧ OnlyVsockSockets u := by
  have kept := release_file_storage free sockets ran
  exact ⟨kept.free, kept.sockets⟩

private theorem erased {k g : KernelData} (h : ReleaseState k g) (t : Task) (sp ft fs)
    (spaces : sp = g.spaces ∨ (sp = g.spaces.erase t.space ∧
      ((live k).any (fun p => p.2.space == t.space)) = false)) :
    ReleaseState k {g with spaces := sp, fileTables := ft, fsContexts := fs} := by
  rcases spaces with rfl | ⟨rfl, unused⟩
  · exact ⟨h.spaces.trans (.same), ⟨h.free.files, h.free.vms⟩, h.socks, h.bytes⟩
  · refine ⟨⟨h.spaces.tasks, h.spaces.groups, h.spaces.host, h.spaces.fs, ?_, ?_⟩,
      ⟨h.free.files, h.free.vms⟩, h.socks, ?_⟩
    · intro id space found
      simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at found
      split at found <;> first | contradiction | exact h.spaces.origin id space found
    · intro id b found holds
      have mem : (id, b) ∈ live k :=
        List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, holds⟩
      have different : t.space ≠ b.space := by
        have apart := List.any_eq_false.mp unused (id, b) mem
        intro eq
        simp [eq] at apart
      rw [← h.spaces.held id b found holds]
      simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
      split <;> first | rfl | exact False.elim (different (Std.LawfulEqCmp.eq_of_compare (by assumption)))

    · apply h.bytes.next (u := {g with spaces := g.spaces.erase t.space, fileTables := ft, fsContexts := fs}) rfl _ (fun _ _ _ _ => rfl)
      intro id space found
      simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at found
      split at found <;> first | contradiction | exact found

private theorem spaceRules (k : KernelData) : ReleaseRules k (ReleaseState k) := by
  constructor
  · intro g h id f
    exact ⟨h.spaces.trans (.same), ⟨h.free.files,h.free.vms⟩, h.socks,h.bytes⟩
  · intro g h time last eq
    rcases eq with rfl | rfl
    · exact ⟨h.spaces.trans (.same), ⟨h.free.files,h.free.vms⟩,h.socks,h.bytes⟩
    · refine ⟨h.spaces.trans (.same), ⟨h.free.files,h.free.vms⟩,h.socks,?_⟩
      apply h.bytes.next (u := (privconst% LinuxUser.ProcessExit LinuxUser.KernelData.retainBacking) {g with time}) rfl (fun _ _ f => f)
      exact fun _ used _ bound => retain_referenced_read (k := {g with time}) used bound
  · rintro g fd h ⟨next, events⟩ one
    exact releaseChecked h one
  · rintro g fd h ⟨next, events⟩ one
    exact releaseFile h one
  · intro g h t sp ft fs spaces _ _
    exact erased h t sp ft fs spaces

theorem release_spaces {k u : KernelData} {task es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : ReleasedSpaces k u := by
  exact (release_fold (spaceRules k) ⟨.same, free, sockets, fun _ _ _ _ => rfl⟩ ran).spaces

theorem release_referenced_bytes {k u : KernelData} {task es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : ReleasedBytes k u :=
  (release_fold (spaceRules k) ⟨.same, free, sockets, fun _ _ _ _ => rfl⟩ ran).bytes

private theorem ReleasedSpaces.absent {k u} (h : ReleasedSpaces k u) {id} (gone : k.space? id = none) :
    u.space? id = none := by
  cases hit : u.space? id with
  | none => rfl
  | some sp => rw [h.origin id sp hit] at gone; contradiction

/-- When another task remains live and none holds the departing space, release erases that
space. This includes a subsequent sweep of driver mappings and backing-page collection. -/
theorem release_erases {k u : KernelData} {task es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) (unused : EraseSpace k task) : u.space? task.space = none := by
  let B (v : KernelData) := ReleaseState k v ∧ v.space? task.space = none
  have release {g : KernelData} (fd) (h : B g) : B (g.releaseOpenFile fd) := by
    have localFrame := releaseFilePure (base := g) fd ⟨.same, h.1.free, h.1.socks, fun _ _ _ _ => rfl⟩
    exact ⟨releaseFilePure fd h.1, localFrame.spaces.absent h.2⟩
  have post : ReleaseAfter B := by
    constructor
    · rintro g fd h ⟨v, es⟩ one
      obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok one
      exact release fd h
    · rintro g fd h ⟨v, es⟩ one
      obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok one
      exact release fd h
    · intro g h time last eq
      refine ⟨(spaceRules k).finalize h.1 time last eq, ?_⟩
      rcases eq with rfl | rfl <;> exact h.2
  have stages := release_fold_to (spaceRules k) post ⟨.same, free, sockets, fun _ _ _ _ => rfl⟩ (task := task)
    (fun h sp ft fs spaces _ _ erasedAt => by
      refine ⟨erased h task sp ft fs spaces, ?_⟩
      rw [erasedAt unused]
      simp [KernelData.space?, Std.TreeMap.getElem?_erase]) ran
  exact stages.2

/-- The release stage marks its caller for notification, drops the CPU and releases that
task's resources. Retry growth, when present, records the original mapping kind. -/
def ExitRelease (k u : KernelData) (tid : Tid) (task : Task) (work : Task.ExitWork) : Prop :=
  ∃ v base events, Grows k v ∧
      base = {v.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none} ∧
      base.releaseDepartedE [task] = .ok (u, events) ∧ ReleasedSpaces base u ∧
      (EraseSpace base task → u.space? task.space = none)

theorem exit_release_raw {ctx last : Syscalls.Context} {out tid task clear} {work : Task.ExitWork}
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (stage : work.stage = .release) (accepted : (Syscalls.Exit.advance work clear).run ctx = .ok (out,last)) :
    out = .exits ∧ ∃ events,
      ({ctx.kernel.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none} : KernelData).releaseDepartedE
        [task] = .ok (last.kernel, events) := by
  unfold Syscalls.Exit.advance at accepted
  obtain ⟨caller, c1, gotCurrent, rest1⟩ := run_bind_ok accepted
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at rest1
  obtain rfl : caller = tid := Option.some.inj (selected.symm.trans current)
  obtain ⟨running, c2, gotTask, rest2⟩ := run_bind_ok rest1
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at rest2
  obtain rfl : task = running := by simpa [KernelData.currentTask?, selected, found] using cur
  have action := Transfers.run_get_bind rest2
  simp only [stage] at action
  try dsimp only at action
  obtain ⟨v, mid, lifted, tail⟩ := run_bind_ok action
  have released := KernelData.releaseDepartedE_of_ok (Walk.run_liftM_gap lifted)
  obtain ⟨_, mid', emitted, rest⟩ := run_bind_ok tail
  cases rest
  rw [Syscalls.setReleased_run] at emitted
  cases emitted
  exact ⟨rfl, _, released⟩

theorem exit_release_result {k : KernelData} {answers cpu r tid task} {work : Task.ExitWork}
    (free : VM.NoKvm k) (sockets : OnlyVsockSockets k) (current : k.current = some tid)
    (found : k.task? tid = some task) (stage : work.stage = .release)
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) : r.outcome = .exits ∧ ExitRelease k r.kernel tid task work := by
  obtain ⟨last, body, eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold Syscalls.advanceExit at body
  apply stack_retries (Q := fun out w => out = .exits ∧ ExitRelease k w tid task work) _ body
  intro ctx last out growth accepted
  have quiet := growth.quiet
  have resources : VM.NoKvm ctx.kernel ∧ OnlyVsockSockets ctx.kernel :=
    growth.induct_state (A := fun z => VM.NoKvm z ∧ OnlyVsockSockets z) ⟨free, sockets⟩ (by
      intro v id st n region hit h
      unfold StackGrowth.grow
      split <;> exact ⟨⟨h.1.files, h.1.vms⟩, h.2⟩)
  have here : ctx.kernel.task? tid = some task := by simpa only [KernelData.task?, quiet.tasks] using found
  obtain ⟨outcome, events, released⟩ := exit_release_raw (quiet.current.trans current) here stage accepted
  let base : KernelData := {ctx.kernel.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none}
  have fk : VM.NoKvm base := ⟨resources.1.files, resources.1.vms⟩
  have net : OnlyVsockSockets base := resources.2
  exact ⟨outcome, ctx.kernel, base, events, growth, rfl, released, release_spaces fk net released,
    release_erases fk net released⟩

end ProvableZdr.Gate.Proof.KernelFrame
