import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockTransfer
import ProvableZdr.Gate.Proof.Machine.ChildIoctl

/-! # File targets of write, writev and pwrite64 (rows 1, 20, 18)

The file targets write through `KernelData.writeFile`, which keeps the ttys (`ttys_writeFile`), and
apply their effect to the kernel the handler read at its start. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

/-! ## File writes keep the ttys -/

theorem ttys_fillHoles (k : KernelData) (file : FileId) (indices : List Nat) :
    (k.fillHoles file indices).ttys = k.ttys := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData => u.ttys = k.ttys) _ _ rfl
  intro u prior index _
  repeat' first | exact prior | split

theorem ttys_syncFile (k : KernelData) (file : FileId) : (k.syncFile file).ttys = k.ttys := by
  unfold KernelData.syncFile
  dsimp only
  split
  · rfl
  · split
    · exact ttys_fillHoles k file _
    · exact ttys_fillHoles k file _

theorem ttys_writeFile (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    (k.writeFile file pos bytes).ttys = k.ttys := by
  unfold KernelData.writeFile
  repeat' first | rfl | exact ttys_syncFile _ file | split

/-! ## The file effects keep the ttys -/

theorem tk_writeEffect {kernel : KernelData} {table : FileTable}
    (c : Files.Write.FileTarget.Context kernel table) (choice : Files.Write.FileTarget.Choice kernel c) :
    TtyKept kernel (Files.Write.effect kernel (.file c) choice).kernel := by
  refine TtyKept.of_ttys ?_
  cases choice with
  | failedBeforeTransfer f =>
    show (if _ then _ else _ : KernelData).ttys = _
    split <;> rfl
  | transferred s =>
    show (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel.ttys = _
    split
    · rfl
    · exact ttys_writeFile _ _ _ _
  | stoppedDuringTransfer s =>
    show (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel.ttys = _
    split <;> exact ttys_writeFile _ _ _ _

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); with_reducible exact tk_writeEffect _ _))

theorem tk_writevEffect {kernel : KernelData} {table : FileTable}
    (c : Files.Writev.FileTarget.Context kernel table)
    (choice : Files.Writev.Choice kernel (.file c)) :
    TtyKept kernel (Files.Writev.effect kernel (.file c) choice).kernel := by
  refine TtyKept.of_ttys ?_
  cases choice with
  | failedBeforeTransfer f =>
    show (if _ then _ else _ : KernelData).ttys = _
    split <;> rfl
  | transferred s =>
    show (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel.ttys = _
    split
    · rfl
    · exact ttys_writeFile _ _ _ _
  | stoppedDuringTransfer s =>
    show (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel.ttys = _
    split <;> exact ttys_writeFile _ _ _ _

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); with_reducible exact tk_writevEffect _ _))

theorem tk_pwriteEffect {kernel : KernelData} {table : FileTable}
    (c : Files.Pwrite64.Context kernel table) (choice : Files.Pwrite64.Choice kernel c) :
    TtyKept kernel (Files.Pwrite64.effect kernel c choice).kernel := by
  refine TtyKept.of_ttys ?_
  cases choice with
  | failedBeforeTransfer f =>
    show (if _ then _ else _ : KernelData).ttys = _
    split <;> rfl
  | transferred s =>
    show (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel.ttys = _
    split
    · rfl
    · exact ttys_writeFile _ _ _ _
  | stoppedDuringTransfer s =>
    show (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel.ttys = _
    split <;> exact ttys_writeFile _ _ _ _

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); with_reducible exact tk_pwriteEffect _ _))

/-! The file targets apply their effect to the kernel `kernel` the handler read at its start, so
they keep the frame from any `k` with `TtyKept k kernel`; the walk's `hwalk_trans` uses `hk`. -/

set_option maxHeartbeats 8000000 in
theorem tk_writeFile {k kernel : KernelData} {table : FileTable} (hk : TtyKept k kernel)
    (d : Files.DescriptorContext kernel table) (space buffer count) :
    From TtyKept k (Files.Write.executeFile d space buffer count) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine tk_writeFile (by assumption) _ _ _ _)

-- `Writev.Choice.read` returns `Writev.Choice k (.file c)`, a definition the walk's reducible
-- steps do not see through: walk it at its unfolded type.
set_option maxHeartbeats 4000000 in
theorem tk_writevChoice {kernel : KernelData} {table : FileTable}
    (c : Files.Writev.FileTarget.Context kernel table) :
    Walk.Act TtyKept (Files.Writev.Choice.read kernel (.file c)) := by
  unfold Files.Writev.Choice.read Files.Writev.FileTarget.Choice.read
  show Walk.Act (α := Files.Writev.FileTarget.Choice kernel c) TtyKept _
  exact Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_writevChoice)

set_option maxHeartbeats 8000000 in
theorem tk_writevFile {k kernel : KernelData} {table : FileTable} (hk : TtyKept k kernel)
    (d : Files.DescriptorContext kernel table) (space vector count) :
    From TtyKept k (Files.Writev.executeFile d space vector count) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine tk_writevFile (by assumption) _ _ _ _)

set_option maxHeartbeats 8000000 in
theorem tk_pwriteFile {k kernel : KernelData} {table : FileTable} (hk : TtyKept k kernel)
    (d : Files.DescriptorContext kernel table) (space position buffer count) :
    From TtyKept k (Files.Pwrite64.executeFile d space position buffer count) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible refine tk_pwriteFile (by assumption) _ _ _ _ _)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
