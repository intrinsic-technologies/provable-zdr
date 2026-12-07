import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadHistory
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadWideLoads
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadWideValues
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadWideChecks

/-! # The executable CBOR head decoder

The fourteen steps below complete the two-, four- and eight-byte loads, byte
reversal and strict-mode checks. The execution walk combines those cases with
the immediate heads, one-byte payloads, error exits and restored call frame.
-/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem wideSteps : WideSteps := by
  intro E h g x y w i es p ok inv sel my step member src
  simp only [widePCs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with atPC | atPC | atPC | atPC | atPC | atPC | atPC | atPC | atPC | atPC | atPC | atPC | atPC | atPC
  · have eq := HPos.pc_injective (q := .f56) atPC
    subst p
    apply reached_next
    apply s_f56 <;> assumption
  · have eq := HPos.pc_injective (q := .f58) atPC
    subst p
    apply reached_next
    apply s_f58 <;> assumption
  · have eq := HPos.pc_injective (q := .f5a) atPC
    subst p
    apply reached_next
    apply s_f5a <;> assumption
  · have eq := HPos.pc_injective (q := .f88) atPC
    subst p
    apply reached_next
    apply s_f88 <;> assumption
  · have eq := HPos.pc_injective (q := .f8b) atPC
    subst p
    apply reached_next
    apply s_f8b <;> assumption
  · have eq := HPos.pc_injective (q := .f8e) atPC
    subst p
    apply reached_next
    apply s_f8e <;> assumption
  · have eq := HPos.pc_injective (q := .f91) atPC
    subst p
    apply reached_next
    apply s_f91 <;> assumption
  · have eq := HPos.pc_injective (q := .f95) atPC
    subst p
    apply reached_next
    apply s_f95 <;> assumption
  · have eq := HPos.pc_injective (q := .fc1) atPC
    subst p
    apply reached_next
    apply s_fc1 <;> assumption
  · have eq := HPos.pc_injective (q := .fc4) atPC
    subst p
    apply reached_next
    apply s_fc4 <;> assumption
  · have eq := HPos.pc_injective (q := .fc8) atPC
    subst p
    apply reached_next
    apply s_fc8 <;> assumption
  · have eq := HPos.pc_injective (q := .fcb) atPC
    subst p
    apply reached_next
    apply s_fcb <;> assumption
  · have eq := HPos.pc_injective (q := .fd0) atPC
    subst p
    apply reached_next
    apply s_fd0 <;> assumption
  · have eq := HPos.pc_injective (q := .fd3) atPC
    subst p
    apply reached_next
    apply s_fd3 <;> assumption

/-- The head decoder contract at the three measured callers and the common return. -/
theorem headLegP (aligned : Receive.Pid1RetAlignedOwn) (frames : Coverage.Pid1LiveFramesOwn) :
    MapMaxDraft.HeadLegP :=
  headLegP_of_wide aligned frames wideSteps

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
