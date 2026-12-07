import ProvableZdr.Gate.Proof.Files.WeightsStorage
import ProvableZdr.Gate.Proof.Files.Caller
import ProvableZdr.Gate.LinuxLemmas.Loader

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem loaded_cursor {arguments options cfg boot choice s}
    (loaded : (Loader.loadInit P Qemu.image arguments options cfg boot choice).toOption = some s) :
    boot.backing.nextPage ≤ s.external.backing.nextPage := by
  obtain rfl := LinuxLemmas.loadInit_build_static (LinuxLemmas.gate_static Qemu.read_image) loaded
  rw [VM.build_backing]
  exact (VM.image_inherited_backing _ _ (LinuxLemmas.initLaunch cfg boot) _).1

theorem weights_boot_cursor {b s} (loaded : sBoot installed gateElf b = some s) :
    222 ≤ s.external.backing.nextPage := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  change (Loader.loadInit P Qemu.image _ _ _ _ b.choice).toOption = some s at loaded
  exact loaded_cursor loaded

private theorem first_cursor {h s} (reached : Reached installed h s) :
    222 ≤ ((h.head?.map (·.before)).getD s).external.backing.nextPage := by
  induction reached with
  | boot _ loaded => exact weights_boot_cursor loaded
  | @snoc h before d after es _ _ ih =>
    cases h <;> exact ih

/-- The linked image layout retains the boot allocation bound even when the
selected state is parked in a pending syscall. -/
theorem reached_weights_cursor {h s w} (inv : Invariant installed h s w) :
    222 ≤ s.external.backing.nextPage := by
  obtain ⟨arg,cfg,choice,_,first,_,grown,_⟩ := inv.endpoint.refined.machine.images.source
  have boot := first_cursor inv.reached
  rw [first,VM.build_backing] at boot
  exact Nat.le_trans boot grown

/-- History induction requires file semantics only when an edge changed
inode 7's contents lookup, including its size. All other decisions use the frozen per-edge contract. -/
theorem weights_storage_history_steps {h s w} (inv : Invariant installed h s w)
    (written : ∀ e ∈ h, ∀ {w} {past : List Edge}, Invariant installed past e.before w →
      Engine.step P e.before e.decision = .next e.after e.events → ModelWriter e → e.before.external.fileSystem.contents.get? 7 ≠ e.after.external.fileSystem.contents.get? 7 →
      WeightsStorage 222 e.before.external →
      ∀ size pages, e.after.external.fileSystem.contents.get? 7 = some (.known size pages) →
        size ≤ weightsBytes ∧ WeightsPageMap 222 pages) : WeightsStorage 222 s.external := by
  have aux {pre now} (reach : Reached installed pre now) :
      ∀ w, Invariant installed pre now w →
      (∀ e ∈ pre, ∀ {w} {past : List Edge}, Invariant installed past e.before w →
      Engine.step P e.before e.decision = .next e.after e.events → ModelWriter e → e.before.external.fileSystem.contents.get? 7 ≠ e.after.external.fileSystem.contents.get? 7 →
      WeightsStorage 222 e.before.external →
        ∀ size pages, e.after.external.fileSystem.contents.get? 7 = some (.known size pages) →
          size ≤ weightsBytes ∧ WeightsPageMap 222 pages) → WeightsStorage 222 now.external := by
    induction reach with
    | boot _ loaded =>
      intro _ _ _
      refine ⟨weights_boot_cursor loaded,?_⟩
      intro size ps found
      rw [(boot_files loaded).1] at found
      change none = some (.known size ps : FileContents) at found
      contradiction
    | @snoc pre before d after es _ accepted ih =>
      intro _ source steps
      let e : Edge := ⟨before,d,after,es⟩
      have located : (pre ++ [e])[pre.length]? = some e := by simp
      obtain ⟨w,prior⟩ := source.prefix pre.length e located
      have beforeInv : Invariant installed pre before w := by simpa [e] using prior
      have old := ih w beforeInv (fun edge member => steps edge (List.mem_append_left _ member))
      refine ⟨reached_weights_cursor source,?_⟩
      by_cases eq : e.before.external.fileSystem.contents.get? 7 = e.after.external.fileSystem.contents.get? 7
      · exact fun size ps found => old.contents size ps (eq.trans found)
      · rcases (source.edges e (by simp [e])).files.1 with unchanged | writer
        · exact (eq unchanged.1).elim
        · exact steps e (by simp [e]) beforeInv accepted writer eq old
  exact aux inv.reached w inv written

end ProvableZdr.Gate.Proof.Files
