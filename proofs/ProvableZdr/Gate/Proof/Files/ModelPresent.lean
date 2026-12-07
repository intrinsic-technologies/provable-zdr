import ProvableZdr.Gate.Contracts.Launch.ExecMetadata
import ProvableZdr.Gate.Proof.Files.OpenMetadata

/-! # Inode 7 stays present up to the exec

Every edge up to the selected exec is a `LaunchMetadataEdge`: it keeps inode 7's lookup, or is
PID 1's `open` or `write`, whose effects only insert or modify metadata entries. So once inode 7
exists it exists at the exec. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls.Files

/-- Inode 7 has metadata. -/
def modelPresent (k : KernelData) : Prop := (k.fileSystem.metadata.get? 7).isSome = true

private theorem present_of_table {k u : KernelData} (old : modelPresent k)
    (same : u.fileSystem.metadata = k.fileSystem.metadata) : modelPresent u := by
  unfold modelPresent; rw [same]; exact old

private theorem present_fill (k : KernelData) (file indices) :
    (k.fillHoles file indices).fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData => u.fileSystem.metadata = k.fileSystem.metadata) indices _ (b := k) rfl
  intro u ih _ _
  repeat' first | exact ih | split

private theorem present_sync (k : KernelData) (file) :
    (k.syncFile file).fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact present_fill _ _ _

private theorem present_write {k : KernelData} (old : modelPresent k) (file pos data) :
    modelPresent (k.writeFile file pos data) := by
  apply present_of_table old
  unfold KernelData.writeFile
  dsimp only
  repeat' first | rfl | exact present_sync _ _ | split

private theorem present_remove {k : KernelData} (old : modelPresent k) (file cred) :
    modelPresent (k.removeFilePrivileges file cred) := by
  unfold modelPresent at *
  change ((k.fileSystem.metadata.modify file (·.removePrivileges cred))[7]?).isSome = true
  rw [Std.TreeMap.getElem?_modify]
  split
  · rename_i equal
    obtain rfl := (Std.LawfulEqCmp.eq_of_compare equal : file = 7)
    simpa only [Option.isSome_map, Std.TreeMap.get?_eq_getElem?] using old
  · simpa only [Std.TreeMap.get?_eq_getElem?] using old

/-- A write keeps inode 7: it may remove privileges, write a prefix or advance an offset. -/
theorem write_effect_present {k : KernelData} {table : FileTable} (old : modelPresent k)
    (context : Write.Context k table) (choice : Write.Choice k context) :
    modelPresent (Write.effect k context choice).kernel := by
  cases context with
  | file ctx =>
    cases choice <;> simp only [Write.effect, file_write_eq]
    all_goals repeat' split
    all_goals first
      | exact old
      | exact present_remove old _ _
      | exact present_remove (present_write old _ _ _) _ _
  | tty ctx =>
    cases choice <;> simp only [Write.effect, tty_write_eq]
    all_goals repeat' split
    all_goals exact old

/-- An open keeps inode 7 (`open_effect_metadata`). -/
theorem open_effect_present {k rs req} (old : modelPresent k) (choice : Open.Choice k rs req) :
    modelPresent (Open.effect k rs req choice).kernel :=
  (open_effect_metadata choice).retains old

private theorem present_agrees {a b : KernelData} (same : launchMetadataAgrees a b)
    (old : modelPresent b) : modelPresent a := by
  unfold modelPresent; rw [same 7 (.inr (.inr rfl))]; exact old

theorem launch_edge_present {e : Edge} (step : LaunchMetadataEdge e)
    (old : modelPresent e.before.external) : modelPresent e.after.external := by
  cases step with
  | unchanged same => exact present_agrees same old
  | opened _ _ reply enter _ _ choice effect =>
    exact present_agrees reply.returned (present_agrees effect
      (open_effect_present (present_agrees enter old) choice))
  | written _ _ reply enter _ ctx choice effect =>
    exact present_agrees reply.returned (present_agrees effect
      (write_effect_present (present_agrees enter old) ctx choice))

/-- Once some edge of the history leaves inode 7 present, it is present at the endpoint. -/
theorem present_history {h s} (reach : Reached installed h s) (edges : ∀ e ∈ h, LaunchMetadataEdge e)
    (created : ∃ e ∈ h, modelPresent e.after.external) : modelPresent s.external := by
  induction reach with
  | boot => obtain ⟨_, mem, _⟩ := created; cases mem
  | @snoc prior before d after es _ _ ih =>
    let edge : Edge := ⟨before, d, after, es⟩
    obtain ⟨e, mem, present⟩ := created
    rcases List.mem_append.mp mem with earlier | last
    · exact launch_edge_present (edges edge (by simp [edge]))
        (ih (fun e mem => edges e (List.mem_append_left _ mem)) ⟨e, earlier, present⟩)
    · rw [List.mem_singleton.mp last] at present
      exact present

end ProvableZdr.Gate.Proof.Files
