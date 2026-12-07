import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ExitRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops

/-! # The document exit rows hold

The zero loop's eight stores lie in the reply buffer `[0x44e040, 0x451040)` (`zero_range`), below
the record body. No live span of the four rows has a SYSCALL or a crypto CALL. `exitRow`'s dead
spans are `ArmExitsNever`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Pid1Entries.Phase

theorem doc_hand : ∀ pc ∈ docRow.byHand, OwnStepKeeps docRow pc := by
  intro pc mem h s w i u es inv _ _ sel at_ _ step a q
  have zr := Sub.Kept.PhaseLoops.zero_range pc mem inv sel at_ step a
  obtain ⟨p, pm, l, r⟩ := q
  simp only [docRow, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  refine Classical.byContradiction fun ne => ?_
  have := zr ne
  simp only at l r
  omega

theorem doc_calls : ∀ p ∈ docRow.live, CallMisses docRow p := by
  intro p mem
  simp only [docRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  subst mem
  exact calls_quiet (by decide +kernel) (by decide +kernel)

theorem exit_calls : ∀ p ∈ exitRow.live, CallMisses exitRow p := by
  intro p mem
  simp only [exitRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact calls_quiet (by decide +kernel) (by decide +kernel)

theorem r11_calls : ∀ p ∈ r11Row.live, CallMisses r11Row p := by
  intro p mem
  simp only [r11Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl <;> exact calls_quiet (by decide +kernel) (by decide +kernel)

theorem ret_calls : ∀ p ∈ retRow.live, CallMisses retRow p := by
  intro p mem
  simp only [retRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl <;> exact calls_quiet (by decide +kernel) (by decide +kernel)

theorem doc_holds {h s w} (inv : Invariant installed h s w) : docRow.Holds h s :=
  Row.holds docRow doc_closed doc_hand doc_calls (fun _ mem => by simp [docRow] at mem) inv

theorem exit_holds (never : ArmExitsNever) {h s w} (inv : Invariant installed h s w) :
    exitRow.Holds h s :=
  Row.holds exitRow exit_closed (fun _ mem => by simp [exitRow] at mem) exit_calls
    (fun p mem => by
      simp only [exitRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with rfl | rfl
      · exact never.1
      · exact never.2) inv

theorem r11_holds {h s w} (inv : Invariant installed h s w) : r11Row.Holds h s :=
  Row.holds r11Row r11_closed (fun _ mem => by simp [r11Row] at mem) r11_calls
    (fun _ mem => by simp [r11Row] at mem) inv

theorem ret_holds {h s w} (inv : Invariant installed h s w) : retRow.Holds h s :=
  Row.holds retRow ret_closed (fun _ mem => by simp [retRow] at mem) ret_calls
    (fun _ mem => by simp [retRow] at mem) inv

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
