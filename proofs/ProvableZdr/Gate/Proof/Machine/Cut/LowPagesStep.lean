import ProvableZdr.Gate.Proof.Machine.Cut.LowResume
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `MachineCuts.lowPagesClear` on every invariant state

Every accepted decision keeps `LowAbsent` (`LowStep.step`): instructions through `LowFloor`, the
reply case (`ReplyLowAbsent`), resumes (`LowStep.resume`), and the table-only
decisions. By induction on the history it holds on every invariant state (`low_absent`). -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs

/-! ## Decisions -/

/-- ReplyLowAbsent. No accepted reply adds a page entry for the virtual pages
`1 ≤ p < lowTop` to PID 1's address space. -/
def ReplyLowAbsent : Prop :=
  ∀ {h s w u es answers}, Invariant installed h s w → MachineInv s →
    Engine.step P s (.reply answers) = .next u es → LowStep s.external u.external

theorem LowStep.step {h s w d u es} (reply : ReplyLowAbsent) (src : ResumeSource) (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es) : LowStep s.external u.external := by
  cases d with
  | run i =>
    exact LowStep.run_edits (KernelFrame.run_edits mi step)
      (imageFloor_of_layout inv.endpoint.refined.machine.images)
  | schedule tid =>
    have frame := KernelFrame.schedule mi step
    exact LowStep.of_tables
      (fun t now => let ⟨old, was, keeps⟩ := frame.tasks.tasks pid1 t now; ⟨old, was, keeps.1.symm⟩)
      frame.stored.spaces
  | reply answers => exact reply inv mi step
  | resume tid answers => exact LowStep.resume src inv mi step
  | network id ev =>
    obtain ⟨tasks, spaces, _, _⟩ := network_child_tables step
    exact LowStep.of_tables (fun t now => ⟨t, by simpa [KernelData.task?, tasks] using now, rfl⟩) spaces
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

/-! ## Every invariant state -/

namespace LowPages

/-- Copy of `KernelPc.reached_snoc` (private there; also copied in `Machine/PauseAbsorbed.lean`). -/
private theorem reached_snoc {g : List Edge} {x : Edge} {t : KernelState}
    (r : Reached installed (g ++ [x]) t) :
    Engine.step P x.before x.decision = .next x.after x.events ∧ x.after = t := by
  generalize hg : g ++ [x] = g2 at r
  cases r with
  | boot _ _ => simp at hg
  | snoc _ step =>
    obtain ⟨_, he⟩ := List.append_inj' hg rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    exact ⟨step, rfl⟩

private theorem boot {s : KernelState} (r : Reached installed [] s) : LowAbsent s.external := by
  generalize hg : ([] : List Edge) = g at r
  cases r with
  | boot ok loaded => exact boot_low_absent ok loaded
  | snoc _ _ => simp at hg

end LowPages

/-- `LowAbsent` on every invariant state, given `MachineInv` on the archive's sources. -/
theorem low_absent (reply : ReplyLowAbsent) (src : ResumeSource) {h s w} (pmi : ∀ e ∈ h, MachineInv e.before)
    (inv : Invariant installed h s w) : LowAbsent s.external := by
  suffices all : ∀ n {h s w}, h.length = n → (∀ e ∈ h, MachineInv e.before) →
      Invariant installed h s w → LowAbsent s.external from all _ rfl pmi inv
  intro n
  induction n with
  | zero =>
    intro h s w len _ inv
    obtain rfl := List.eq_nil_of_length_eq_zero len
    exact LowPages.boot inv.reached
  | succ n ih =>
    intro h s w len pmi inv
    have ne : h ≠ [] := by rintro rfl; simp at len
    obtain ⟨g, x, rfl⟩ : ∃ g x, h = g ++ [x] :=
      ⟨h.dropLast, h.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    obtain ⟨w0, i0⟩ := inv.prefix g.length x (by simp)
    rw [List.take_left' rfl] at i0
    obtain ⟨step, rfl⟩ := LowPages.reached_snoc inv.reached
    have before : LowAbsent x.before.external :=
      ih (by simpa using len) (fun e m => pmi e (List.mem_append_left _ m)) i0
    exact LowStep.step reply src i0 (pmi x (List.mem_append_right _ (List.mem_singleton_self x))) step before

/-- `MachineCuts.lowPagesClear` at the target of every accepted decision. -/
theorem lowPagesClear_step (reply : ReplyLowAbsent) (src : ResumeSource) {h s w d u es} (pmi : ∀ e ∈ h, MachineInv e.before)
    (inv : Invariant installed h s w) (mi : MachineInv s) (step : Engine.step P s d = .next u es) :
    ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none :=
  LowAbsent.gateByte (LowStep.step reply src inv mi step (low_absent reply src pmi inv))

end ProvableZdr.Gate.Proof.Cut
