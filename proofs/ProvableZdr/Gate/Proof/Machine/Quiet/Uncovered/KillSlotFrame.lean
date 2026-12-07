import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSlotClears
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources Sub.MTruncate

theorem slot_frame {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (off : ∀ i, d = .run i → Control.selected s → s.RIP ∉ childSlotWriterPCs)
    (j : Nat) (lt : j < 8) : Control.gateByte u (0x451098+j) = Control.gateByte s (0x451098+j) :=
  SlotLoose.childSlotStep_of_spill_src Pid1Prov.outputSpill inv src (fun split => src_at src split) step off _
    (.inr ⟨Nat.le_add_right _ _,by omega⟩)

theorem since_bytes {h s w pre e post} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (split : h = pre ++ e :: post) (zero : SlotZero e.after)
    (off : ∀ x ∈ post, ∀ i, x.decision = .run i → Control.selected x.before → x.before.RIP ∉ childSlotWriterPCs) :
    SlotZero s := by
  induction post generalizing pre e with
  | nil => rw [(PhaseSrc.reached_link inv.reached split).1 rfl]; exact zero
  | cons x xs ih =>
    have cut : h = (pre ++ [e]) ++ x :: xs := by simp [split]
    obtain ⟨_,prior⟩ := inv_at inv cut
    have same := (PhaseSrc.reached_link inv.reached split).2.1 x xs rfl
    apply ih cut _ (fun y mem => off y (List.mem_cons_of_mem _ mem))
    intro j lt
    rw [slot_frame prior (src_at src cut) (step_at inv cut) (off x List.mem_cons_self) j lt,same]
    exact zero j lt

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
