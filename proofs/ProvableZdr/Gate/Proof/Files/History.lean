import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem init_files {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    s.external.fileSystem = boot.fileSystem ∧ ∃ t,
      s.external.task? pid1 = some t ∧ t.credentials.fsuid = 0 ∧ t.credentials.fsgid = 0 ∧
      s.external.fsContext? t.fsContext = some boot.fsContext := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  exact ⟨rfl, _, rfl, rfl, rfl, rfl⟩

theorem boot_files {b s} (loaded : sBoot installed gateElf b = some s) :
    s.external.fileSystem = (bootRoot gateElf b.minor).tree ∧ ∃ t,
      s.external.task? pid1 = some t ∧ t.credentials.fsuid = 0 ∧ t.credentials.fsgid = 0 ∧
      s.external.fsContext? t.fsContext = some {umask := 0o022, currentDirectory := 0} := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact init_files (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded

theorem boot_model_absent (minor : Nat) :
    (bootRoot gateElf minor).tree.nextFile = 7 ∧
    (bootRoot gateElf minor).tree.metadata.get? 7 = none ∧
    ((bootRoot gateElf minor).tree.directories.get? 0).bind
      (fun d => d.entries.get? Llama2c.ckptName) = none := by
  refine ⟨rfl, rfl, Option.isNone_iff_eq_none.mp ?_⟩
  change (((bootRoot gateElf 0).tree.directories.get? 0).bind
    (fun d => d.entries.get? Llama2c.ckptName)).isNone = true
  decide +kernel

/-- The single possible allocator increment over all observed edges counts lasting
creations, including an inode linked by an open which ultimately returned an error. -/
def allocated (edge : Edge) : Bool :=
  edge.after.external.fileSystem.nextFile != edge.before.external.fileSystem.nextFile

theorem allocator_history {h s} (reached : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) :
    s.external.fileSystem.nextFile = 7 + h.countP allocated ∧ h.countP allocated ≤ 1 := by
  induction reached with
  | boot _ loaded =>
    rw [(boot_files loaded).1]
    exact ⟨rfl, by decide⟩
  | @snoc hist before d after es prior step ih =>
    obtain ⟨count, bound⟩ := ih (fun e member => files e (List.mem_append_left _ member))
    have last := (files ⟨before,d,after,es⟩ (by simp)).2.2.1
    change after.external.fileSystem.nextFile = before.external.fileSystem.nextFile ∨
      before.external.fileSystem.nextFile = 7 ∧ after.external.fileSystem.nextFile = 8 ∧ _ at last
    rcases last with same | ⟨was,now,_⟩
    · simpa [allocated,same] using And.intro count bound
    · have eq : 7 = 7 + hist.countP allocated := was.symm.trans count
      have none : hist.countP allocated = 0 := Nat.add_left_cancel (show 7 + hist.countP allocated = 7 + 0 from eq.symm)
      simp [allocated,was,now,none]

/-- Every earlier permitted file update preserves the metadata of the root directory. -/
theorem root_metadata_history {h s} (reached : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) :
    s.external.fileSystem.metadata.get? 0 =
      some {metadata .directory 0o755 with linkCount := 3} := by
  induction reached with
  | boot _ loaded =>
    rw [(boot_files loaded).1]
    rfl
  | @snoc hist before d after es prior step ih =>
    have preserved := (files ⟨before,d,after,es⟩ (by simp)).2.2.2.2.2.1 0 (by decide)
    exact preserved.symm.trans (ih (fun e member => files e (List.mem_append_left _ member)))

end ProvableZdr.Gate.Proof.Files
