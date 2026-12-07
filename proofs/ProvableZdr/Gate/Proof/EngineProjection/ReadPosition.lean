import ProvableZdr.Gate.Proof.EngineProjection.FilePosition
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.StatLeaves

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Quiet.Handlers.Walk

/-- A kernel transition preserves signed offsets on every inode description. -/
structure Keeps (k u : KernelData) : Prop where
  apply : Bounded k.openFiles → Bounded u.openFiles

instance : Pre Keeps where
  refl _ := ⟨fun bounded {_ _ _} row target => bounded row target⟩
  trans first last := ⟨fun bounded {_ _ _} row target => last.apply (first.apply bounded) row target⟩

theorem Keeps.same {k u : KernelData} (files : u.openFiles = k.openFiles := by rfl) : Keeps k u := by
  exact ⟨fun old {_ _ _} row target => old (files ▸ row) target⟩

private theorem memory {k u : KernelData} (frame : Procs.MemoryFrame k u) : Keeps k u := by
  cases frame
  exact .same

private theorem copied {k u : KernelData} {a bytes} (h : k.copyToUser a bytes = some u) : Keeps k u :=
  memory (Procs.MemoryFrame.copy h)

private theorem scattered {k u : KernelData} {bufs bytes} (h : Files.writeIovecBytes k bufs bytes = some u) : Keeps k u := by
  induction bufs generalizing k bytes with
  | nil => cases h; exact .same
  | cons b rest ih =>
    cases bytes with
    | nil => cases h; exact .same
    | cons x xs =>
      simp only [Files.writeIovecBytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨m,one,tail⟩ := h
      exact Pre.trans (copied one) (ih tail)

private theorem changed {k u : KernelData} (frame : Keeps k u) (v : BitVec 64) (id : OpenFileId)
    (f : OpenFile) {n : Nat} (le : n ≤ Files.maxFileOffset) :
    Keeps k (Effect.returning v (u.setOpenFileOffset id f n)).kernel :=
  ⟨fun old {_ _ _} got target => setOffset (frame.apply old) id f le got target⟩

local macro_rules | `(tactic| hwalk_leaf) => `(tactic| exact Keeps.same)

private theorem effectRead {k kernel table} (prior : Keeps k kernel)
    (context : Files.Read.FileTarget.Context kernel table) (choice : Files.Read.FileTarget.Choice kernel context) :
    From Keeps k (Files.Read.effect kernel (.file context) choice) := by
  unfold Files.Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  cases choice with
  | failedBeforeTransfer failure => exact From.ret _
  | transferred success =>
    have le := Nat.le_trans success.count.bounded (Nat.le_of_eq success.regular.bound_eq)
    have bound := readRange context.rangeValid le
    repeat' jwalk
    exact From.setKernel (Pre.trans prior (changed (copied (by assumption)) _ _ _ bound))
  | stoppedDuringTransfer stopped =>
    have le := Nat.le_trans stopped.copied.property (Nat.le_of_eq stopped.regular.bound_eq)
    have bound := readRange context.rangeValid le
    repeat' jwalk
    all_goals apply From.setKernel; apply Pre.trans prior
    all_goals first | exact changed (copied (by assumption)) _ _ _ bound | exact copied (by assumption)

private theorem effectReadv {k kernel table} (prior : Keeps k kernel)
    (context : Files.Readv.Context kernel table) (choice : Files.Readv.Choice kernel context) :
    From Keeps k (Files.Readv.effect kernel context choice) := by
  unfold Files.Readv.effect
  cases choice with
  | failedBeforeTransfer failure => exact From.ret _
  | transferred success =>
    have le := Nat.le_trans success.count.bounded (Nat.le_of_eq success.regular.bound_eq)
    have bound := readRange context.rangeValid le
    repeat' jwalk
    exact From.setKernel (Pre.trans prior (changed (scattered (by assumption)) _ _ _ bound))
  | stoppedDuringTransfer stopped =>
    have le := Nat.le_trans stopped.copied.property (Nat.le_of_eq stopped.regular.bound_eq)
    have bound := readRange context.rangeValid le
    repeat' jwalk
    all_goals apply From.setKernel; apply Pre.trans prior
    all_goals first | exact changed (scattered (by assumption)) _ _ _ bound | exact scattered (by assumption)

set_option maxHeartbeats 1800000 in
theorem readFile {k kernel : KernelData} (prior : Keeps k kernel) {table : FileTable}
    (file : Files.DescriptorContext kernel table) space buf n : From Keeps k (Files.Read.executeFile file space buf n) := by
  unfold Files.Read.executeFile
  repeat' first | with_reducible apply effectRead prior | jwalk

set_option maxHeartbeats 1800000 in
theorem readvFile {k kernel : KernelData} (prior : Keeps k kernel) {table : FileTable}
    (file : Files.DescriptorContext kernel table) space vec n : From Keeps k (Files.Readv.executeFile file space vec n) := by
  unfold Files.Readv.executeFile
  repeat' first | with_reducible apply effectReadv prior | jwalk

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
