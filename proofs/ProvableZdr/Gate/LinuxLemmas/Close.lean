import LinuxUser.Syscalls.Files.Close
import LinuxUserProofs.VM.Close
import LinuxUser.ProcessExit
import LinuxUser.Syscalls.Files.DescriptorReplacement

/-!
# Event-pairing adapters for open-file release, `close`, and `dup2`/`dup3` (lean-x86)

In lean-x86, `KernelData.releaseOpenFile : KernelData` and
`releaseOpenFileChecked : Except String KernelData` are pure (failing with `pipeReleaseGap?`),
while socket close outputs are emitted separately by `Syscalls.setReleased` (one output for each
socket present before the release and absent afterward).

This module pairs those pure releases with their emitted events for the gate frame proofs:
- `releaseOpenFileE`, `releaseOpenFileCheckedE`, and `releaseOpenFilesChecked` pair the release
  with `releaseOutputs` (the events `setReleased` emits) and map gaps to `Stop.gap`;
- `Close.effectE` and `Close.execute_eq` rewrite `Close.execute` to `Close.executeE` over
  `effectE`;
- `DescriptorReplacement.installE`, `effectE`, and `execute_eq` give the matching event-paired
  form for `dup2`/`dup3` (`setKernelAndEmit` and `watchedReleaseGap?` wrap the corresponding
  release and gap checks).
-/

namespace LinuxUser

namespace KernelData

/-- What releasing a socket gives the network (`Syscalls.setReleased`'s private
`releaseOutput?`). -/
def releaseOutput? (socket : Socket) : Option Socket.NetworkOutput :=
  match socket.protocolState with
  | .vsock (.connected ..) => some .vsockClose
  | .vsock .unconnected | .vsock (.connecting _) | .vsock (.failed ..) => none

/-- The outputs `Syscalls.setReleased after` emits from a state whose kernel is `before`: one for
each socket of `before` that `after` no longer holds. -/
def releaseOutputs (before after : KernelData) : List Event :=
  before.sockets.sockets.toList.filterMap fun (id, socket) =>
    if after.sockets.sockets.contains id then none
    else (releaseOutput? socket).map (Event.socketOutput id)

theorem releaseOutputs_congr {before before' after : KernelData}
    (same : before'.sockets = before.sockets) :
    releaseOutputs before' after = releaseOutputs before after := by
  unfold releaseOutputs; rw [same]

theorem releaseOutputs_of_sockets {before after : KernelData}
    (same : after.sockets = before.sockets) : releaseOutputs before after = [] := by
  unfold releaseOutputs
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨id, socket⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  have : before.sockets.sockets.contains id = true := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]; rfl
  simp [same, this]

theorem releaseOutputs_self (k : KernelData) : releaseOutputs k k = [] :=
  releaseOutputs_of_sockets rfl

/-- Every release output is the close of a vsock socket. -/
theorem mem_releaseOutputs {before after : KernelData} {e : Event}
    (mem : e ∈ releaseOutputs before after) :
    ∃ id, e = .socketOutput id .vsockClose ∧ ¬ after.sockets.sockets.contains id ∧
      ∃ socket, (id, socket) ∈ before.sockets.sockets.toList := by
  unfold releaseOutputs at mem
  rw [List.mem_filterMap] at mem
  obtain ⟨⟨id, socket⟩, mem, out⟩ := mem
  dsimp only at out
  split at out
  · contradiction
  · rename_i gone
    unfold releaseOutput? at out
    split at out
    · cases out; exact ⟨id, rfl, gone, socket, mem⟩
    all_goals contradiction

theorem modifyFileTable_sockets (k : KernelData) (id : FileTableId) (f : FileTable → FileTable) :
    (k.modifyFileTable id f).sockets = k.sockets := rfl

/-- Release gap check (`pipeReleaseGap?`; only pipes carry a release gap in lean-x86). -/
abbrev watchedReleaseGap? (s : KernelData) (file : OpenFileId) : Option String :=
  s.pipeReleaseGap? file

private theorem consume_sockets (k : KernelData) (id : OpenFileId) :
    (k.consumeEventfdCounter id).2.sockets = k.sockets := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

theorem releaseKvmVmIrqfds_sockets (k : KernelData) (vm : KvmVmId) :
    (k.releaseKvmVmIrqfds vm).sockets = k.sockets := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u : KernelData => u.sockets = k.sockets) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (consume_sockets u reg.openFileId).trans before

theorem releaseDriverFile_sockets (k : KernelData) (file : OpenFileId) :
    (k.releaseDriverFile file).sockets = k.sockets := by
  unfold KernelData.releaseDriverFile
  repeat' first | rfl | exact releaseKvmVmIrqfds_sockets k _ | split

theorem releaseDriverReferences_sockets (k : KernelData) (file : OpenFileId) :
    (k.releaseDriverReferences file).sockets = k.sockets := by
  have irq (s : KernelData) : (s.releaseEventfdIrqfd file).sockets = s.sockets := by
    unfold KernelData.releaseEventfdIrqfd
    apply List.foldlRecOn (motive := fun u : KernelData => u.sockets = s.sockets) _ _ rfl
    rintro _ prior ⟨_,_⟩ _; exact prior
  have io (s : KernelData) : (s.releaseEventfdIoeventfds file).sockets = s.sockets := by
    unfold KernelData.releaseEventfdIoeventfds
    apply List.foldlRecOn (motive := fun u : KernelData => u.sockets = s.sockets) _ _ rfl
    rintro _ prior ⟨_,_⟩ _; exact prior
  unfold KernelData.releaseDriverReferences
  repeat' first | rfl | exact (io _).trans (irq _) | split

/-- Release via `releasedFileResources` followed by erasing the released description's socket. -/
theorem releaseOpenFile_eq (s : KernelData) (file : OpenFileId) :
    s.releaseOpenFile file =
      if s.openFileHeld file then s else
      match (s.openFiles.openFiles.get? file).map (·.target.testSocket) with
      | some (KindTest.is id) =>
        { LinuxUserProofs.VM.releasedFileResources s file with
          sockets.sockets := (LinuxUserProofs.VM.releasedFileResources s file).sockets.sockets.erase id }
      | some KindTest.isNot | some KindTest.unknown | none =>
        LinuxUserProofs.VM.releasedFileResources s file := by
  unfold releaseOpenFile LinuxUserProofs.VM.releasedFileResources
  split
  · rfl
  · dsimp only
    generalize Option.map (fun x => x.target.testSocket) (s.openFiles.openFiles.get? file) = m
    rcases m with _ | (_ | _ | _) <;> rfl

theorem releasedFileResources_sockets (s : KernelData) (file : OpenFileId) :
    (LinuxUserProofs.VM.releasedFileResources s file).sockets = s.sockets := by
  have base : ((s.releaseDriverFile file).releaseDriverReferences file).sockets = s.sockets :=
    (releaseDriverReferences_sockets _ file).trans (releaseDriverFile_sockets s file)
  unfold LinuxUserProofs.VM.releasedFileResources
  dsimp only
  repeat' split
  all_goals
    dsimp only [KernelData.dropUnopenedPipes, KernelData.notifyPipeReaders,
      KernelData.notifyPipeWriters]
    exact base

set_option maxHeartbeats 800000 in
/-- The release changes the socket table only by erasing one socket: the released
description's. -/
theorem releaseOpenFile_sockets (s : KernelData) (file : OpenFileId) :
    (s.releaseOpenFile file).sockets = s.sockets ∨
      ∃ id, (s.releaseOpenFile file).sockets =
        { s.sockets with sockets := s.sockets.sockets.erase id } := by
  have base : ((s.releaseDriverFile file).releaseDriverReferences file).sockets = s.sockets :=
    (releaseDriverReferences_sockets _ file).trans (releaseDriverFile_sockets s file)
  unfold releaseOpenFile
  split
  · exact .inl rfl
  · dsimp only
    repeat' split
    all_goals
      dsimp only [KernelData.dropUnopenedPipes, KernelData.notifyPipeReaders,
        KernelData.notifyPipeWriters]
      try rw [base]
    all_goals first
      | exact .inl rfl
      | exact .inr ⟨_, rfl⟩
      | exact .inl base

/-- A socket the released state holds was already there, unchanged. -/
theorem releaseOpenFile_socket? {s : KernelData} {file : OpenFileId} {id : SocketId} {sock : Socket}
    (found : (s.releaseOpenFile file).socket? id = some sock) : s.socket? id = some sock := by
  rcases releaseOpenFile_sockets s file with same | ⟨gone, erased⟩
  · simpa only [KernelData.socket?, same] using found
  · simp only [KernelData.socket?, SocketTable.socket?, erased, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase] at found ⊢
    split at found
    · contradiction
    · exact found

/-- `releaseOpenFile` paired with its `releaseOutputs`. -/
def releaseOpenFileE (s : KernelData) (file : OpenFileId) :
    Except Syscalls.Stop (KernelData × List Event) :=
  .ok (s.releaseOpenFile file, releaseOutputs s (s.releaseOpenFile file))

/-- `releaseOpenFileChecked` paired with its `releaseOutputs`, mapping gaps to `Stop.gap`. -/
def releaseOpenFileCheckedE (s : KernelData) (file : OpenFileId) :
    Except Syscalls.Stop (KernelData × List Event) :=
  match s.releaseOpenFileChecked file with
  | .ok k => .ok (k, releaseOutputs s k)
  | .error reason => .error (.gap reason)

/-- The old `releaseOpenFilesChecked`: the checked releases in order, with the outputs of the
whole fold, as `Syscalls.resumeStep` emits them. -/
def releaseOpenFilesChecked (s : KernelData) (files : List OpenFileId) :
    Except Syscalls.Stop (KernelData × List Event) :=
  match files.foldlM (fun current file => current.releaseOpenFileChecked file) s with
  | .ok k => .ok (k, releaseOutputs s k)
  | .error reason => .error (.gap reason)

theorem releaseOpenFileChecked_eq (s : KernelData) (file : OpenFileId) :
    s.releaseOpenFileChecked file =
      match s.pipeReleaseGap? file with
      | some reason => .error reason
      | none => .ok (s.releaseOpenFile file) := by
  unfold releaseOpenFileChecked
  cases s.pipeReleaseGap? file <;> rfl

theorem releaseOpenFileChecked_ok {s u : KernelData} {file : OpenFileId}
    (ran : s.releaseOpenFileChecked file = .ok u) :
    s.pipeReleaseGap? file = none ∧ u = s.releaseOpenFile file := by
  rw [releaseOpenFileChecked_eq] at ran
  split at ran
  · contradiction
  · cases ran; exact ⟨by assumption, rfl⟩

theorem releaseOpenFileCheckedE_eq (s : KernelData) (file : OpenFileId) :
    s.releaseOpenFileCheckedE file =
      match s.pipeReleaseGap? file with
      | some reason => .error (.gap reason)
      | none => s.releaseOpenFileE file := by
  unfold releaseOpenFileCheckedE
  rw [releaseOpenFileChecked_eq]
  cases s.pipeReleaseGap? file <;> rfl

theorem releaseOpenFileCheckedE_ok {s u : KernelData} {file : OpenFileId} {events : List Event}
    (ran : s.releaseOpenFileCheckedE file = .ok (u, events)) :
    s.pipeReleaseGap? file = none ∧ u = s.releaseOpenFile file ∧ events = releaseOutputs s u := by
  rw [releaseOpenFileCheckedE_eq] at ran
  split at ran
  · contradiction
  · cases ran; exact ⟨by assumption, rfl, rfl⟩

theorem releaseOpenFileCheckedE_of_ok {s u : KernelData} {file : OpenFileId}
    (ran : s.releaseOpenFileChecked file = .ok u) :
    s.releaseOpenFileCheckedE file = .ok (u, releaseOutputs s u) := by
  unfold releaseOpenFileCheckedE; rw [ran]

theorem releaseOpenFileCheckedE_of_gap {s : KernelData} {file : OpenFileId}
    (none : s.pipeReleaseGap? file = none) :
    s.releaseOpenFileCheckedE file = s.releaseOpenFileE file := by
  rw [releaseOpenFileCheckedE_eq, none]

theorem releaseOpenFileE_ok {s u : KernelData} {file : OpenFileId} {events : List Event}
    (ran : s.releaseOpenFileE file = .ok (u, events)) :
    u = s.releaseOpenFile file ∧ events = releaseOutputs s u := by
  cases ran; exact ⟨rfl, rfl⟩

/-- What a release keeps: the proofs package's `ReleaseKept` without its sockets, which lose at most the
released description's socket (`releaseOpenFile_sockets`). -/
structure ReleaseOpenKept (k k' : KernelData) : Prop where
  current : k'.current = k.current
  tasks : k'.tasks = k.tasks
  spaces : k'.spaces = k.spaces
  backing : k'.backing = k.backing
  processes : k'.processes = k.processes
  fileSystem : k'.fileSystem = k.fileSystem
  ttys : k'.ttys = k.ttys
  noKvm : LinuxUserProofs.VM.NoKvm k'

theorem releaseOpenFile_kept {s : KernelData} (free : LinuxUserProofs.VM.NoKvm s)
    (file : OpenFileId) : ReleaseOpenKept s (s.releaseOpenFile file) := by
  have kept := LinuxUserProofs.VM.releasedFileResources_kept free file
  rw [releaseOpenFile_eq]
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, free⟩
  · split
    · exact ⟨kept.current, kept.tasks, kept.spaces, kept.backing, kept.processes,
        kept.fileSystem, kept.ttys, ⟨kept.noKvm.files, kept.noKvm.vms⟩⟩
    all_goals exact ⟨kept.current, kept.tasks, kept.spaces, kept.backing, kept.processes,
      kept.fileSystem, kept.ttys, kept.noKvm⟩

theorem releaseOpenFileCheckedE_kept {s u : KernelData} {file : OpenFileId} {events : List Event}
    (free : LinuxUserProofs.VM.NoKvm s) (ran : s.releaseOpenFileCheckedE file = .ok (u, events)) :
    ReleaseOpenKept s u := by
  obtain ⟨-, rfl, -⟩ := releaseOpenFileCheckedE_ok ran
  exact releaseOpenFile_kept free file

theorem releaseOpenFilesChecked_ok {s u : KernelData} {files : List OpenFileId}
    {events : List Event} (ran : s.releaseOpenFilesChecked files = .ok (u, events)) :
    files.foldlM (fun current file => current.releaseOpenFileChecked file) s = .ok u ∧
      events = releaseOutputs s u := by
  unfold releaseOpenFilesChecked at ran
  split at ran
  · rename_i k fold; cases ran; exact ⟨fold, rfl⟩
  · contradiction

/-- Induction over the checked release fold, for a property of each step's state. -/
theorem releaseFold_rec (motive : KernelData → Prop) {s u : KernelData} {files : List OpenFileId}
    (start : motive s)
    (step : ∀ k file u, motive k → k.pipeReleaseGap? file = none → u = k.releaseOpenFile file →
      motive u)
    (ran : files.foldlM (fun current file => current.releaseOpenFileChecked file) s = .ok u) :
    motive u := by
  induction files generalizing s with
  | nil => cases ran; exact start
  | cons file rest ih =>
    rw [List.foldlM_cons] at ran
    cases released : s.releaseOpenFileChecked file with
    | error reason => rw [released] at ran; contradiction
    | ok mid =>
      rw [released] at ran
      obtain ⟨gap, rfl⟩ := releaseOpenFileChecked_ok released
      exact ih (step _ _ _ start gap rfl) ran

/-- A relation from the fold's start to each step's state, closed under one release. -/
theorem releaseFold_trans (rel : KernelData → KernelData → Prop) {s u : KernelData}
    {files : List OpenFileId} (refl : rel s s)
    (step : ∀ k file, rel s k → k.pipeReleaseGap? file = none → rel s (k.releaseOpenFile file))
    (ran : files.foldlM (fun current file => current.releaseOpenFileChecked file) s = .ok u) :
    rel s u :=
  releaseFold_rec (rel s) refl (fun k file u r g e => e ▸ step k file r g) ran

/-- `releaseDeparted` paired with the outputs `setReleased` emits (exit `.release` and exec). -/
def releaseDepartedE (s : KernelData) (departed : List Task) :
    Except Syscalls.Stop (KernelData × List Event) :=
  match s.releaseDeparted departed with
  | .ok k => .ok (k, releaseOutputs s k)
  | .error reason => .error (.gap reason)

theorem releaseDepartedE_of_ok {s u : KernelData} {departed : List Task}
    (ran : s.releaseDeparted departed = .ok u) :
    s.releaseDepartedE departed = .ok (u, releaseOutputs s u) := by
  unfold releaseDepartedE; rw [ran]

theorem releaseDepartedE_ok {s u : KernelData} {departed : List Task} {events : List Event}
    (ran : s.releaseDepartedE departed = .ok (u, events)) :
    s.releaseDeparted departed = .ok u ∧ events = releaseOutputs s u := by
  unfold releaseDepartedE at ran
  split at ran
  · rename_i k found; cases ran; exact ⟨found, rfl⟩
  · contradiction

namespace DepartedFold

/-- The kernel a loop state of `releaseDeparted` carries. -/
class Carrier (α : Type) where
  kernel : α → KernelData

instance : Carrier KernelData := ⟨id⟩
instance {α : Type} : Carrier (MProd α KernelData) := ⟨MProd.snd⟩
instance {α : Type} [Carrier α] : Carrier (ForInStep α) :=
  ⟨fun x => match x with | .done a | .yield a => Carrier.kernel a⟩

/-- Every successful result carries a kernel with `P`. -/
def Holds (P : KernelData → Prop) {ε α : Type} [Carrier α] (x : Except ε α) : Prop :=
  ∀ a, x = .ok a → P (Carrier.kernel a)

theorem holdsPure {P : KernelData → Prop} {ε α : Type} [Carrier α] {a : α}
    (ok : P (Carrier.kernel a)) : Holds P (pure a : Except ε α) := by
  intro _ h; cases h; exact ok

theorem holdsThrow {P : KernelData → Prop} {ε α : Type} [Carrier α] (e : ε) :
    Holds P (throw e : Except ε α) := by
  intro _ h; cases h

theorem holdsThrowBind {P : KernelData → Prop} {ε α β : Type} [Carrier β] (e : ε)
    (f : α → Except ε β) : Holds P ((throw e : Except ε α) >>= f) := by
  intro _ h; cases h

theorem holdsBind {P : KernelData → Prop} {ε α β : Type} [Carrier α] [Carrier β]
    {x : Except ε α} {f : α → Except ε β} (one : Holds P x)
    (two : ∀ a, P (Carrier.kernel a) → Holds P (f a)) : Holds P (x >>= f) := by
  intro b ran
  cases v : x with
  | error err => rw [v] at ran; contradiction
  | ok a => rw [v] at ran; exact two a (one _ v) b ran

theorem holdsLoop {P : KernelData → Prop} {ε α β : Type} [Carrier β] (items : List α) {b : β}
    {f : α → β → Except ε (ForInStep β)} (old : P (Carrier.kernel b))
    (run : ∀ i a, P (Carrier.kernel a) → Holds P (f i a)) :
    Holds P (forIn items b f) := by
  induction items generalizing b with
  | nil => simp only [List.forIn_nil]; exact holdsPure old
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply holdsBind (run x b old)
    rintro (z | z) kept
    · exact holdsPure kept
    · exact ih kept

end DepartedFold

set_option maxHeartbeats 1600000 in
/-- Induction over `releaseDeparted`: a property kept by the erasure of a departing task's space,
descriptor table and fs context, by each release of a description, and by the final clock and
backing updates. -/
theorem releaseDeparted_rec (P : KernelData → Prop) {s u : KernelData} {departed : List Task}
    (start : P s)
    (erase : ∀ k sp ft fs, P k → (sp = k.spaces ∨ ∃ a, sp = k.spaces.erase a) →
      (ft = k.fileTables ∨ ∃ a, ft = k.fileTables.erase a) →
      (fs = k.fsContexts ∨ ∃ a, fs = k.fsContexts.erase a) →
      P {k with spaces := sp, fileTables := ft, fsContexts := fs})
    (release : ∀ k file, P k → P (k.releaseOpenFile file))
    (time : ∀ k t, P k → P {k with time := t})
    (backing : ∀ k pages, P k → P {k with backing := {k.backing with pages := pages}})
    (ran : s.releaseDeparted departed = .ok u) : P u := by
  have checked (k : KernelData) (file : OpenFileId) (h : P k) :
      DepartedFold.Holds P (k.releaseOpenFileChecked file) := by
    intro v ok
    obtain ⟨-, rfl⟩ := releaseOpenFileChecked_ok ok
    exact release k file h
  apply (show DepartedFold.Holds P (s.releaseDeparted departed) from ?_) u ran
  unfold releaseDeparted
  repeat' first
    | assumption
    | (apply checked <;> assumption)
    | exact release _ _ (by assumption)
    | exact erase _ _ _ _ (by assumption)
        (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
        (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
        (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
    | exact backing _ _ (time _ _ (by assumption))
    | exact time _ _ (by assumption)
    | apply DepartedFold.holdsThrow
    | apply DepartedFold.holdsThrowBind
    | (refine DepartedFold.holdsLoop _ ?_ (fun item acc h => ?_))
    | (refine DepartedFold.holdsBind ?_ (fun result h => ?_))
    | apply DepartedFold.holdsPure
    | dsimp only
    | split

set_option maxHeartbeats 1600000 in
/-- `releaseDeparted_rec` for one departing task: the erased space, descriptor table and fs
context are that task's. -/
theorem releaseDeparted_one_rec (P : KernelData → Prop) {s u : KernelData} {task : Task}
    (start : P s)
    (erase : ∀ k sp ft fs, P k → (sp = k.spaces ∨ sp = k.spaces.erase task.space) →
      (ft = k.fileTables ∨ ft = k.fileTables.erase task.fileTable) →
      (fs = k.fsContexts ∨ fs = k.fsContexts.erase task.fsContext) →
      P {k with spaces := sp, fileTables := ft, fsContexts := fs})
    (release : ∀ k file, P k → P (k.releaseOpenFile file))
    (time : ∀ k t, P k → P {k with time := t})
    (backing : ∀ k pages, P k → P {k with backing := {k.backing with pages := pages}})
    (ran : s.releaseDeparted [task] = .ok u) : P u := by
  have checked (k : KernelData) (file : OpenFileId) (h : P k) :
      DepartedFold.Holds P (k.releaseOpenFileChecked file) := by
    intro v ok
    obtain ⟨-, rfl⟩ := releaseOpenFileChecked_ok ok
    exact release k file h
  apply (show DepartedFold.Holds P (s.releaseDeparted [task]) from ?_) u ran
  unfold releaseDeparted
  simp only [List.forIn_cons, List.forIn_nil]
  repeat' first
    | assumption
    | (apply checked <;> assumption)
    | exact release _ _ (by assumption)
    | exact erase _ _ _ _ (by assumption)
        (by first | exact .inl rfl | exact .inr rfl)
        (by first | exact .inl rfl | exact .inr rfl)
        (by first | exact .inl rfl | exact .inr rfl)
    | exact backing _ _ (time _ _ (by assumption))
    | exact time _ _ (by assumption)
    | apply DepartedFold.holdsThrow
    | apply DepartedFold.holdsThrowBind
    | (refine DepartedFold.holdsLoop _ ?_ (fun item acc h => ?_))
    | (refine DepartedFold.holdsBind ?_ (fun result h => ?_))
    | apply DepartedFold.holdsPure
    | dsimp only
    | split

end KernelData

namespace Syscalls

/-- Install a release transition together with its emitted events. -/
def setKernelAndEmit (transition : Except Stop (KernelData × List Event)) : SysM Unit := do
  let (kernel, events) ← liftM transition
  modify fun context => { context with kernel := kernel, events := context.events ++ events }

/-- `setReleased` emits `releaseOutputs` of the state's kernel. -/
theorem setReleased_eq (kernel : KernelData) :
    setReleased kernel = modify fun context =>
      { context with
        kernel := kernel
        events := context.events ++ KernelData.releaseOutputs context.kernel kernel } := rfl

theorem setReleased_run (kernel : KernelData) (ctx : Context) :
    (setReleased kernel).run ctx = .ok ((),
      { ctx with
        kernel := kernel
        events := ctx.events ++ KernelData.releaseOutputs ctx.kernel kernel }) := rfl

theorem applyRelease_run (effect : Effect) (ctx : Context) :
    (applyRelease effect).run ctx = .ok (effect.value,
      { ctx with
        kernel := effect.kernel
        events := ctx.events ++ KernelData.releaseOutputs ctx.kernel effect.kernel }) := rfl

/-- Exit's `.release` stage and exec install `releaseDeparted` with `setReleased`: the old
`setKernelAndEmit` of `releaseDepartedE`, from a kernel with the state's sockets. -/
theorem releasedDeparted_run (k : KernelData) (departed : List Task) (ctx : Context)
    (same : k.sockets = ctx.kernel.sockets) :
    (do setReleased (← liftM ((k.releaseDeparted departed).mapError Stop.gap)) : SysM Unit).run ctx =
      (setKernelAndEmit (k.releaseDepartedE departed)).run ctx := by
  unfold KernelData.releaseDepartedE
  cases k.releaseDeparted departed with
  | error reason => rfl
  | ok u =>
    show (setReleased u).run ctx = _
    rw [setReleased_run, KernelData.releaseOutputs_congr same.symm]
    rfl

namespace Files.Close

variable {table : FileTable}

/-- The old `Close.effect`: the checked release, with its outputs. -/
def effectE (kernel : KernelData) (caller : Task) (context : DescriptorContext kernel table)
    (choice : Choice) : Except Stop (Effect × List Event) := do
  let kernel := kernel.modifyFileTable caller.fileTable (·.erase context.descriptor)
  let (kernel, events) ← kernel.releaseOpenFileCheckedE context.entry.openFileId
  match choice with
  | .complete => return (.returning 0 kernel, events)

theorem effectE_ok {kernel : KernelData} {caller : Task} {context : DescriptorContext kernel table}
    {choice : Choice} {out : Effect} {events : List Event}
    (ran : effectE kernel caller context choice = .ok (out, events)) :
    ∃ next, out = .returning 0 next ∧
      (kernel.modifyFileTable caller.fileTable (·.erase context.descriptor)).releaseOpenFileCheckedE
        context.entry.openFileId = .ok (next, events) := by
  unfold effectE at ran
  dsimp only at ran
  cases choice
  cases released : (kernel.modifyFileTable caller.fileTable (·.erase context.descriptor)).releaseOpenFileCheckedE
      context.entry.openFileId with
  | error err => rw [released] at ran; contradiction
  | ok pair =>
    obtain ⟨next, out'⟩ := pair
    rw [released] at ran
    cases ran
    exact ⟨_, rfl, rfl⟩

/-- When the gap check passed, `effectE` is `effect` with the outputs of its release. -/
theorem effectE_of_gap {kernel : KernelData} {caller : Task} {context : DescriptorContext kernel table}
    (choice : Choice)
    (none : (kernel.modifyFileTable caller.fileTable (·.erase context.descriptor)).pipeReleaseGap?
      context.entry.openFileId = none) :
    effectE kernel caller context choice = .ok (effect kernel caller context choice,
      KernelData.releaseOutputs kernel (effect kernel caller context choice).kernel) := by
  cases choice
  unfold effectE
  dsimp only
  rw [KernelData.releaseOpenFileCheckedE_of_gap none]
  rfl

/-- The old `Close.execute`, over `effectE`. -/
def executeE (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let some context ← descriptorContext? kernel table arguments.descriptor.toNat
    | return Errno.EBADF.result
  let caller ← getCurrentTask
  let closed := kernel.modifyFileTable caller.fileTable (·.erase context.descriptor)
  if let some reason := closed.pipeReleaseGap? context.entry.openFileId then
    throw (.gap reason)
  let choice ← Choice.read
  let (result, events) ← liftM (effectE kernel caller context choice)
  modify fun ctx => { ctx with events := ctx.events ++ events }
  applyEffect result

private theorem run_bind_ok {α β : Type} {x : SysM α} {f : α → SysM β} {s s'' : Context} {b : β}
    (h : (x >>= f).run s = .ok (b, s'')) : ∃ a s', x.run s = .ok (a, s') ∧ (f a).run s' = .ok (b, s'') := by
  rw [StateT.run_bind] at h
  cases hx : x.run s with
  | error e => rw [hx] at h; contradiction
  | ok p => obtain ⟨a, s'⟩ := p; rw [hx] at h; exact ⟨a, s', rfl, h⟩

theorem readAnswer_kernel {ctx ctx' : Context} {answer : Answer}
    (ran : readAnswer.run ctx = .ok (answer, ctx')) : ctx'.kernel = ctx.kernel := by
  unfold readAnswer at ran
  obtain ⟨c0, c0', h0, ran⟩ := run_bind_ok ran
  simp only [StateT.run_get, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  split at ran
  · contradiction
  · obtain ⟨_, c1, h1, ran⟩ := run_bind_ok ran
    simp only [StateT.run_set, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    simp only [StateT.run_pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, rfl⟩ := ran
    rfl

theorem read_kernel {ctx ctx' : Context} {choice : Choice}
    (ran : Choice.read.run ctx = .ok (choice, ctx')) : ctx'.kernel = ctx.kernel := by
  unfold Choice.read at ran
  obtain ⟨answer, c1, h1, ran⟩ := run_bind_ok ran
  have := readAnswer_kernel h1
  split at ran
  · simp only [StateT.run_pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, rfl⟩ := ran
    exact this
  · contradiction

private theorem bind_run_congr {α β : Type} {x : SysM α} {f g : α → SysM β} {s : Context}
    (h : ∀ a s', x.run s = .ok (a, s') → (f a).run s' = (g a).run s') :
    (x >>= f).run s = (x >>= g).run s := by
  simp only [StateT.run_bind]
  cases hx : x.run s with
  | error e => rfl
  | ok p => obtain ⟨a, s'⟩ := p; exact h a s' hx

private theorem throw_bind_run {α β : Type} (e : Stop) (f : α → SysM β) (s : Context) :
    ((throw e : SysM α) >>= f).run s = .error e := rfl

private theorem getFileTable_state {c c' : Context} {t : FileTable}
    (ran : getFileTable.run c = .ok (t, c')) : c' = c := by
  simp only [getFileTable, StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran
  · cases ran; rfl
  · contradiction

private theorem getCurrentTask_state {c c' : Context} {t : Task}
    (ran : getCurrentTask.run c = .ok (t, c')) : c' = c := by
  simp only [getCurrentTask, StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran
  · cases ran; rfl
  · contradiction

private theorem descriptorContext_state {kernel : KernelData} {table : FileTable} {n : Nat}
    {c c' : Context} {d} (ran : (descriptorContext? kernel table n).run c = .ok (d, c')) : c' = c := by
  unfold descriptorContext? at ran
  repeat' split at ran
  all_goals (cases ran; rfl)

/-- `Close.execute` is the old program over `effectE`. -/
theorem execute_eq (arguments : Arguments) : execute arguments = executeE arguments := by
  funext ctx
  show (execute arguments).run ctx = (executeE arguments).run ctx
  unfold execute executeE
  apply bind_run_congr
  rintro s0 c0 h0
  cases h0
  apply bind_run_congr
  rintro table c1 h1
  have e1 := getFileTable_state h1
  subst e1
  apply bind_run_congr
  rintro d c2 h2
  have e2 := descriptorContext_state h2
  subst e2
  cases d with
  | none => rfl
  | some context =>
    try dsimp only
    apply bind_run_congr
    rintro caller c3 h3
    have e3 := getCurrentTask_state h3
    subst e3
    try dsimp only
    cases none : (c3.kernel.modifyFileTable caller.fileTable (·.erase context.descriptor)).pipeReleaseGap?
        context.entry.openFileId with
    | some reason =>
      try dsimp only
      rw [throw_bind_run, throw_bind_run]
    | none =>
      try dsimp only
      simp only [StateT.run_bind]
      cases h4 : Choice.read.run c3 with
      | error e => rfl
      | ok p =>
        obtain ⟨choice, c4⟩ := p
        have kernel' : c4.kernel = c3.kernel := read_kernel h4
        show (applyRelease (effect c3.kernel caller context choice)).run c4 =
          (do
            let (result, events) ← liftM (effectE c3.kernel caller context choice)
            modify fun ctx => { ctx with events := ctx.events ++ events }
            applyEffect result : SysM (BitVec 64)).run c4
        rw [applyRelease_run, effectE_of_gap choice none, kernel']
        rfl

end Files.Close

namespace Files.DescriptorReplacement

/-- The old `install`: the checked release of the replaced description, with its outputs. -/
def installE (kernel : KernelData) (caller : Task) {table : FileTable}
    (old : DescriptorContext kernel table) (replaced : Option (DescriptorContext kernel table))
    (newDescriptor : DescriptorNumber) (closeOnExec : Bool) : Except Stop (KernelData × List Event) :=
  let entry : DescriptorEntry := { openFileId := old.entry.openFileId, closeOnExec }
  let kernel := kernel.modifyFileTable caller.fileTable (·.insert newDescriptor entry)
  match replaced with
  | some replaced => kernel.releaseOpenFileCheckedE replaced.entry.openFileId
  | none => .ok (kernel, [])

/-- The old `effect`, over `installE`. -/
def effectE (kernel : KernelData) (caller : Task) {table : FileTable}
    {descriptorCeiling : Option Nat} {shared : Bool} (old : DescriptorContext kernel table)
    (replaced : Option (DescriptorContext kernel table)) (newDescriptor : DescriptorNumber)
    (closeOnExec : Bool) : Choice table descriptorCeiling newDescriptor shared →
      Except Stop (Effect × List Event)
  | .installed _ | .installedAfterAnswer _ => do
    let (kernel, events) ← installE kernel caller old replaced newDescriptor closeOnExec
    return (.returning ((BitVec.ofNat 32 newDescriptor).signExtend 64) kernel, events)
  | .growthFailed error _ => .ok (.returning (ksysDup3Errno error).result kernel, [])
  | .busy _ => .ok (.returning Errno.EBUSY.result kernel, [])

/-- Where `execute`'s gap check passed (or the choice releases nothing), `effectE` is `effect`
with the outputs of its release. -/
theorem effectE_of_gap (kernel : KernelData) (caller : Task) {table : FileTable}
    {descriptorCeiling : Option Nat} {shared : Bool} (old : DescriptorContext kernel table)
    (replaced : Option (DescriptorContext kernel table)) (newDescriptor : DescriptorNumber)
    (closeOnExec : Bool) (choice : Choice table descriptorCeiling newDescriptor shared)
    (gap : ∀ r, replaced = some r →
      (kernel.modifyFileTable caller.fileTable
          (·.insert newDescriptor ⟨old.entry.openFileId, closeOnExec⟩)).pipeReleaseGap?
          r.entry.openFileId = none ∨
        (∃ error allowed, choice = .growthFailed error allowed) ∨ (∃ reserved, choice = .busy reserved)) :
    effectE kernel caller old replaced newDescriptor closeOnExec choice =
      .ok (effect kernel caller old replaced newDescriptor closeOnExec choice,
        KernelData.releaseOutputs kernel
          (effect kernel caller old replaced newDescriptor closeOnExec choice).kernel) := by
  have quiet : KernelData.releaseOutputs kernel kernel = [] := KernelData.releaseOutputs_self kernel
  have inserted : KernelData.releaseOutputs kernel (kernel.modifyFileTable caller.fileTable
      (·.insert newDescriptor ⟨old.entry.openFileId, closeOnExec⟩)) = [] :=
    KernelData.releaseOutputs_of_sockets (KernelData.modifyFileTable_sockets _ _ _)
  have released (r : DescriptorContext kernel table)
      (g : (kernel.modifyFileTable caller.fileTable
          (·.insert newDescriptor ⟨old.entry.openFileId, closeOnExec⟩)).pipeReleaseGap?
          r.entry.openFileId = none) :
      installE kernel caller old (some r) newDescriptor closeOnExec =
        .ok (install kernel caller old (some r) newDescriptor closeOnExec,
          KernelData.releaseOutputs kernel (install kernel caller old (some r) newDescriptor closeOnExec)) := by
    unfold installE install
    dsimp only
    rw [KernelData.releaseOpenFileCheckedE_of_gap g]
    unfold KernelData.releaseOpenFileE
    rw [KernelData.releaseOutputs_congr (KernelData.modifyFileTable_sockets _ _ _)]
  cases choice with
  | growthFailed error allowed =>
    show Except.ok _ = Except.ok (_, KernelData.releaseOutputs kernel kernel)
    rw [quiet]; rfl
  | busy reserved =>
    show Except.ok _ = Except.ok (_, KernelData.releaseOutputs kernel kernel)
    rw [quiet]; rfl
  | installed unread =>
    cases replaced with
    | none =>
      show Except.ok _ = Except.ok (_, KernelData.releaseOutputs kernel (kernel.modifyFileTable
        caller.fileTable (·.insert newDescriptor ⟨old.entry.openFileId, closeOnExec⟩)))
      rw [inserted]; rfl
    | some r =>
      rcases gap r rfl with g | ⟨_, _, bad⟩ | ⟨_, bad⟩
      · unfold effectE
        rw [released r g]
        rfl
      all_goals cases bad
  | installedAfterAnswer reads =>
    cases replaced with
    | none =>
      show Except.ok _ = Except.ok (_, KernelData.releaseOutputs kernel (kernel.modifyFileTable
        caller.fileTable (·.insert newDescriptor ⟨old.entry.openFileId, closeOnExec⟩)))
      rw [inserted]; rfl
    | some r =>
      rcases gap r rfl with g | ⟨_, _, bad⟩ | ⟨_, bad⟩
      · unfold effectE
        rw [released r g]
        rfl
      all_goals cases bad

/-- The old `execute` tail, where `execute`'s gap check passed. -/
theorem tail_run (kernel : KernelData) (caller : Task) {table : FileTable}
    {descriptorCeiling : Option Nat} {shared : Bool} (old : DescriptorContext kernel table)
    (replaced : Option (DescriptorContext kernel table)) (newDescriptor : DescriptorNumber)
    (closeOnExec : Bool) (choice : Choice table descriptorCeiling newDescriptor shared)
    (ctx : Context) (same : ctx.kernel = kernel)
    (gap : ∀ r, replaced = some r →
      (kernel.modifyFileTable caller.fileTable
          (·.insert newDescriptor ⟨old.entry.openFileId, closeOnExec⟩)).pipeReleaseGap?
          r.entry.openFileId = none ∨
        (∃ error allowed, choice = .growthFailed error allowed) ∨ (∃ reserved, choice = .busy reserved)) :
    (applyRelease (effect kernel caller old replaced newDescriptor closeOnExec choice)).run ctx =
      (do
        let (result, events) ← liftM (effectE kernel caller old replaced newDescriptor closeOnExec choice)
        modify fun ctx => { ctx with events := ctx.events ++ events }
        applyEffect result : SysM (BitVec 64)).run ctx := by
  subst same
  rw [applyRelease_run, effectE_of_gap _ caller old replaced newDescriptor closeOnExec choice gap]
  rfl

/-- `ksys_dup3` after its flag and equal-descriptor checks, with the old tail over `effectE`. -/
def executeE (oldDescriptor newDescriptor : DescriptorNumber) (closeOnExec : Bool) :
    SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let limit ← resourceLimit RLIMIT_NOFILE
  if limit.soft.toNat ≤ newDescriptor then return Errno.EBADF.result
  let some old ← descriptorContext? kernel table oldDescriptor
    | return Errno.EBADF.result
  let replaced ← descriptorContext? kernel table newDescriptor
  if isDangling kernel table newDescriptor then
    return Errno.EBUSY.result
  let callerTid ← getCurrent
  let caller ← getCurrentTask
  let choice ← Choice.read table kernel.descriptorCeilingNat newDescriptor
    (kernel.fileTableShared callerTid caller.fileTable)
  if choice matches .installed _ | .installedAfterAnswer _ then
    if let some replaced := replaced then
      let entry : DescriptorEntry := { openFileId := old.entry.openFileId, closeOnExec }
      let installed := kernel.modifyFileTable caller.fileTable (·.insert newDescriptor entry)
      if let some reason := installed.pipeReleaseGap? replaced.entry.openFileId then
        throw (.gap reason)
  let (result, events) ← liftM (effectE kernel caller old replaced newDescriptor closeOnExec choice)
  modify fun ctx => { ctx with events := ctx.events ++ events }
  applyEffect result

private theorem resourceLimit_state {c c' : Context} {r : Nat} {l : ResourceLimit}
    (ran : (resourceLimit r).run c = .ok (l, c')) : c' = c := by
  unfold resourceLimit at ran
  obtain ⟨p, c1, h1, rest⟩ := Close.run_bind_ok ran
  have e1 : c1 = c := by
    simp only [getProcess, StateT.run_bind, StateT.run_get, pure_bind] at h1
    split at h1
    · cases h1; rfl
    · contradiction
  subst e1
  unfold Recorded.require liftRequire at rest
  split at rest
  · cases rest; rfl
  · contradiction

/-- A step that leaves the state as it was, under the same continuation on both sides. -/
private theorem bind_run_congr_same {α β : Type} {x : SysM α} {f g : α → SysM β} {s : Context}
    (keeps : ∀ a s', x.run s = .ok (a, s') → s' = s)
    (h : ∀ a, x.run s = .ok (a, s) → (f a).run s = (g a).run s) :
    (x >>= f).run s = (x >>= g).run s := by
  apply Close.bind_run_congr
  intro a s' hx
  have e := keeps a s' hx
  subst e
  exact h a hx

private theorem get_bind_run {β : Type} (f g : Context → SysM β) (ctx : Context)
    (h : (f ctx).run ctx = (g ctx).run ctx) :
    ((get : SysM Context) >>= f).run ctx = ((get : SysM Context) >>= g).run ctx := h

private theorem getCurrent_state {c c' : Context} {t : Tid}
    (ran : getCurrent.run c = .ok (t, c')) : c' = c := by
  simp only [getCurrent, StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran
  · cases ran; rfl
  · contradiction

theorem read_kernel {table : FileTable} {ceiling : Option Nat} {n : DescriptorNumber} {shared : Bool}
    {ctx ctx' : Context} {choice : Choice table ceiling n shared}
    (ran : (Choice.read table ceiling n shared).run ctx = .ok (choice, ctx')) :
    ctx'.kernel = ctx.kernel := by
  unfold Choice.read at ran
  split at ran
  · obtain ⟨answer, c1, h1, ran⟩ := Close.run_bind_ok ran
    have kept := Close.readAnswer_kernel h1
    repeat' split at ran
    all_goals first
      | contradiction
      | (simp only [StateT.run_pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
         obtain ⟨-, rfl⟩ := ran
         exact kept)
  · simp only [StateT.run_pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, rfl⟩ := ran
    rfl

/-- `DescriptorReplacement.execute` is the new program with the old tail over `effectE`. -/
theorem execute_eq (oldDescriptor newDescriptor : DescriptorNumber) (closeOnExec : Bool) :
    execute oldDescriptor newDescriptor closeOnExec = executeE oldDescriptor newDescriptor closeOnExec := by
  funext ctx
  show (execute oldDescriptor newDescriptor closeOnExec).run ctx =
    (executeE oldDescriptor newDescriptor closeOnExec).run ctx
  unfold execute executeE
  apply get_bind_run
  dsimp only
  apply bind_run_congr_same (fun _ _ h => Close.getFileTable_state h)
  intro table _
  apply bind_run_congr_same (fun _ _ h => resourceLimit_state h)
  intro limit _
  by_cases hl : limit.soft.toNat ≤ newDescriptor
  · simp only [hl, ↓reduceIte]
  · simp only [hl, ↓reduceIte]
    apply bind_run_congr_same (fun _ _ h => Close.descriptorContext_state h)
    intro d _
    cases d with
    | none => rfl
    | some old =>
      try dsimp only
      apply bind_run_congr_same (fun _ _ h => Close.descriptorContext_state h)
      intro replaced _
      by_cases hd : isDangling ctx.kernel table newDescriptor = true
      · simp only [hd, ↓reduceIte]
      · simp only [hd, ↓reduceIte, Bool.false_eq_true]
        apply bind_run_congr_same (fun _ _ h => getCurrent_state h)
        intro tid _
        apply bind_run_congr_same (fun _ _ h => Close.getCurrentTask_state h)
        intro caller _
        apply Close.bind_run_congr
        rintro choice c7 h7
        have same := read_kernel h7
        cases choice with
        | growthFailed error allowed =>
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact tail_run _ caller old replaced newDescriptor closeOnExec _ c7 same
            (fun _ _ => .inr (.inl ⟨_, _, rfl⟩))
        | busy reserved =>
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact tail_run _ caller old replaced newDescriptor closeOnExec _ c7 same
            (fun _ _ => .inr (.inr ⟨_, rfl⟩))
        | installed unread =>
          dsimp only
          simp only [↓reduceIte]
          cases replaced with
          | none =>
            dsimp only
            exact tail_run _ caller old none newDescriptor closeOnExec _ c7 same (fun _ e => nomatch e)
          | some r =>
            dsimp only
            cases g : (ctx.kernel.modifyFileTable caller.fileTable
                (·.insert newDescriptor ⟨old.entry.openFileId, closeOnExec⟩)).pipeReleaseGap?
                r.entry.openFileId with
            | some reason => rfl
            | none =>
              dsimp only
              exact tail_run _ caller old (some r) newDescriptor closeOnExec _ c7 same
                (fun _ e => by cases e; exact .inl g)
        | installedAfterAnswer reads =>
          dsimp only
          simp only [↓reduceIte]
          cases replaced with
          | none =>
            dsimp only
            exact tail_run _ caller old none newDescriptor closeOnExec _ c7 same (fun _ e => nomatch e)
          | some r =>
            dsimp only
            cases g : (ctx.kernel.modifyFileTable caller.fileTable
                (·.insert newDescriptor ⟨old.entry.openFileId, closeOnExec⟩)).pipeReleaseGap?
                r.entry.openFileId with
            | some reason => rfl
            | none =>
              dsimp only
              exact tail_run _ caller old (some r) newDescriptor closeOnExec _ c7 same
                (fun _ e => by cases e; exact .inl g)

end Files.DescriptorReplacement

end Syscalls

end LinuxUser
