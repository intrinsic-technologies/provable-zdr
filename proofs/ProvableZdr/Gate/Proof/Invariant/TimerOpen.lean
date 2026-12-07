import ProvableZdr.Gate.Proof.Invariant.NoArmedTimer
import ProvableZdr.Gate.Proof.Files.OpenReferences
import ProvableZdr.Gate.Contracts.Sink.Growth
import ProvableZdr.Gate.Proof.Invariant.TimerTable
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Files.SignalDequeue
import ProvableZdr.Gate.Contracts.Sink.ReplyCompletion

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser Syscalls Syscalls.Files

theorem NoTimerfd.install {k : KernelData} (old : NoTimerfd k) (table fd opened clo)
    (target : ∀ timer, opened.target ≠ .timerfd timer) :
    NoTimerfd (k.installOpenFile table fd opened clo) := by
  intro id f timer found
  change (k.openFiles.openFiles.insert k.freshOpenFile opened)[id]? = some f at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact target timer
  · exact old id f timer found

private def openView (k : KernelData) := (k.openFiles, k.hostFacts, k.tasks, k.processes)

private theorem filled_view (k : KernelData) (file : FileId) (indices : List Nat) :
    openView (k.fillHoles file indices) = openView k := by
  induction indices generalizing k with
  | nil => rfl
  | cons index tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    change openView (KernelData.fillHoles _ file tail) = _
    rw [ih]
    split <;> first | rfl | split <;> rfl

private theorem synced_view (k : KernelData) (file : FileId) :
    openView (k.syncFile file) = openView k := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact filled_view k file _

private theorem truncate_contents_view (k : KernelData) (file size) :
    openView (k.truncateFileContents file size) = openView k := by
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact synced_view _ _

private theorem truncate_view (k : KernelData) (file size cred) :
    openView (k.truncateFile file size cred) = openView k := by
  unfold KernelData.truncateFile
  split <;> first | rfl | exact truncate_contents_view _ _ _

local macro "openTargetSource" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenReferences `ProvableZdr.Gate.Proof.Files.opened_source))
local macro "openCreate" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))
local macro "openTruncate" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))

private theorem truncate_open_view (k : KernelData) (rs file md req) :
    openView (openTruncate k rs file md req) = openView k := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
  split <;> first | exact truncate_view _ _ _ _ | rfl

/-- An open of an existing inode installs a file or a driver description.
Creation, truncation and every failed open likewise preserve timerfd absence. -/
theorem open_effect_no_timerfd {k rs req} (old : NoTimerfd k) (choice : Open.Choice k rs req) :
    NoTimerfd (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting reservation path copied file md found flags target next got =>
    obtain ⟨rfl,source⟩ := openTargetSource got
    apply NoTimerfd.install (old.of_files (congrArg Prod.fst (truncate_open_view _ rs file md req)))
    rcases source with rfl | ⟨d,rfl,_⟩ <;> intro timer eq <;> contradiction
  | created reservation path copied parent name md found inode fresh =>
    let made := (openCreate k rs parent name md req inode).2
    apply NoTimerfd.install (k := made) old rs.fileTableId reservation.descriptor
      ⟨.file k.freshFile,0,Open.openStatus req.flags⟩ (req.flags &&& OpenFlags.O_CLOEXEC != 0)
    intro timer eq
    contradiction
  | failed err why =>
    cases why <;> try exact old
    case truncation st =>
      cases st <;> first | exact old | exact old.of_files (congrArg Prod.fst (truncate_contents_view _ _ _))

/-- Opening a description may update the file table and backing, while the
scheduler facts used by signal delivery stay unchanged. -/
theorem open_effect_delivery {k rs req} (ready : Proof.Files.DeliveryReady k)
    (choice : Open.Choice k rs req) : Proof.Files.DeliveryReady (Open.effect k rs req choice).kernel := by
  let observe (v : KernelData) := (v.hostFacts,v.tasks,v.processes)
  have same : observe (Open.effect k rs req choice).kernel = observe k := by
    cases choice with
    | openedExisting _ _ _ file md _ _ target next got =>
      obtain ⟨rfl,_⟩ := openTargetSource got
      exact congrArg Prod.snd (truncate_open_view _ rs file md req)
    | created => rfl
    | failed err why =>
      cases why <;> try rfl
      case truncation st => cases st <;> first | rfl | exact congrArg Prod.snd (truncate_contents_view _ _ _)
  obtain ⟨host, tables⟩ := Prod.mk.inj same
  obtain ⟨tasks, procs⟩ := Prod.mk.inj tables
  refine ⟨?_, ?_, ?_⟩
  · rw [host]; exact ready.root
  · simpa only [KernelData.task?, tasks] using ready.init
  · intro pid group found
    exact ready.actions pid group (by simpa only [KernelData.process?, procs] using found)

end ProvableZdr.Gate.Proof.Timerfd
