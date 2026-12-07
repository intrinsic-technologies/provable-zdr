import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockBase

/-! # Tty frames of open and openat (rows 2, 257)

Both rows run `Open.Request.execute` on a normalized request; both have the empty footprint, so
only the tty half of `HandlerEffect` (`handlerFrame_of_tty`). The answer decoding
(`Open.Choice.read`) only reads; the effect installs a description, may create or truncate a
file, and opens a device node, whose drivers leave the kernel as it was. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 4000000 in
theorem tk_openResources : Walk.Act TtyKept Files.Open.Resources.read :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_openResources)

set_option maxHeartbeats 8000000 in
theorem tk_openChoice (k res r) : Walk.Act TtyKept (Files.Open.Choice.read k res r) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_openChoice)

theorem except_map_ok {ε α β : Type} {f : α → β} {e : Except ε α} {b : β}
    (h : e.map f = .ok b) : ∃ a, e = .ok a ∧ f a = b := by
  cases e with
  | error _ => simp [Except.map] at h
  | ok a =>
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨a, rfl, h⟩

/-- A driver's open leaves the kernel: no modeled driver has state an open changes. -/
theorem openDevice_kernel {k : KernelData} {n : FileId} {d : SpecialDevice}
    {df : DriverFile} {k' : KernelData} (h : k.openDevice n d = .ok (df, k')) : k' = k := by
  unfold KernelData.openDevice at h
  split at h
  · cases h
  · split at h
    · rename_i driver _
      cases driver <;> simp only [Driver.open] at h
      all_goals first
        | (cases h; rfl)
        | (split at h <;> first | (cases h; rfl) | (cases h; done))
    · cases h

/-- The open of an existing file leaves the kernel. -/
theorem openTarget_kernel {k : KernelData} {r : Files.Open.Request} {f : FileId}
    {m : FileMetadata} {o : OpenTarget} {k' : KernelData}
    (h : Files.Open.openTarget k r f m = .ok (o, k')) : k' = k := by
  unfold Files.Open.openTarget at h
  split at h
  · cases h; rfl
  · split at h
    all_goals first
      | (cases h; rfl)
      | (cases h; done)
      | (obtain ⟨⟨df, k''⟩, e, hk⟩ := except_map_ok h
         dsimp only at hk
         obtain ⟨-, rfl⟩ := Prod.mk.inj hk
         exact openDevice_kernel e)

theorem ttys_truncateFileContents (k : KernelData) (file size : Nat) :
    (k.truncateFileContents file size).ttys = k.ttys := by
  unfold KernelData.truncateFileContents
  split
  · rfl
  · unfold KernelData.syncFile; dsimp only; split
    · rfl
    · split
      · unfold KernelData.fillHoles
        exact List.foldlRecOn (motive := fun (u : KernelData) => u.ttys = k.ttys)
          _ _ rfl (fun _ ih _ _ => by repeat' first | exact ih | split)
      · unfold KernelData.fillHoles
        exact List.foldlRecOn (motive := fun (u : KernelData) => u.ttys = k.ttys)
          _ _ rfl (fun _ ih _ _ => by repeat' first | exact ih | split)

theorem ttys_truncateFile (k : KernelData) (file size : Nat) (creds : Credentials) :
    (k.truncateFile file size creds).ttys = k.ttys := by
  unfold KernelData.truncateFile
  split
  · rfl
  · exact ttys_truncateFileContents k file size

theorem ttys_truncateOnOpen (k : KernelData) (res : Files.Open.Resources) (file : FileId)
    (metadata : FileMetadata) (r : Files.Open.Request) :
    ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.truncateOnOpen)
      k res file metadata r).ttys = k.ttys := by
  show (if _ then _ else _ : KernelData).ttys = _
  split
  · exact ttys_truncateFile _ _ _ _
  · rfl

set_option maxHeartbeats 4000000 in
theorem tk_openEffect (k res r c) : TtyKept k (Files.Open.effect k res r c).kernel := by
  cases c with
  | failed e f =>
    cases f
    all_goals first
      | exact TtyKept.refl _
      | exact TtyKept.of_ttys rfl
      | (rename_i st
         cases st
         · exact TtyKept.refl _
         · exact TtyKept.of_ttys (ttys_truncateFileContents _ _ _))
  | openedExisting _ _ _ file metadata _ _ _ _ opening =>
    obtain rfl := openTarget_kernel opening
    exact TtyKept.trans (TtyKept.of_ttys (ttys_truncateOnOpen _ res file metadata r))
      (TtyKept.of_ttys rfl)
  | created => exact TtyKept.of_ttys rfl

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); exact tk_openEffect _ _ _ _))

set_option maxHeartbeats 4000000 in
theorem tk_openRequest (r) : Walk.Act TtyKept (Files.Open.Request.execute r) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

theorem frame_2 : HandlerFrame 2 (Handler.returning fun raw => growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))) :=
  handlerFrame_of_tty rfl fun _ => act_returning (tty_growing (tk_openRequest _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
