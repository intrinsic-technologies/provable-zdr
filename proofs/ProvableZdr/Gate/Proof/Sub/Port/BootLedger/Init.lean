import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Ingress
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.Contracts.Boot.Fetch

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- Boot-case lemma for `bootLedger_init`. -/
theorem init_state {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : BootState [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := LinuxUserProofs.TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  have marker : MarkerOnly s := by
    intro n f held
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨_, _, _, _, entry, _, opened⟩ := held
    rw [boot_no_files loaded entry.openFileId] at opened
    cases opened
  have fresh : Stage.fresh.Holds [] := ⟨rfl, rfl, rfl⟩
  refine BootState.of_rows (ProcessDomain.onlyTask (ProcessDomain.boot loaded)) rfl
    (Pid1Positions.of_selected sel ?_) rfl rfl
  have none : callers [] = [] := rfl
  unfold bootRow
  rw [none]
  have pc : (ThreadContext.capture s).RIP = 0x400000 := bm.entry
  simp only [entryRow, pc]
  split
  · exact ⟨fresh, marker⟩
  · rename_i no; exact absurd (by decide) no

/-- Boot case for the boot ledger. -/
theorem bootLedger_init {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : BootLedger [] s :=
  fun _ => init_state ok loaded

end ProvableZdr.Gate.Proof.Boot
