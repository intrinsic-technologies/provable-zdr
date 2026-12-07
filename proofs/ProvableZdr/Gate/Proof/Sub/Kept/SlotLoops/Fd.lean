import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.FdScrubSrc

/-! # PID 1's loop stores keep the BSS descriptor bytes (slot loops)

`BssFdAddress` (`ACTIVE` `0x44e001`, the pipes `[0x451080, 0x451098)`, `model_fd`
`[0x5510dc, 0x5510e0)`) in place of the child slot, at every store of `mainLoopPCs` except the
pipe loop's `0x400699`, which writes the pipes:
* the scrubs write `[0x4510c0, 0x5510d0)`: the byte loop below `0x4510c7` (`IA`), the unrolled
  loop below its end pointer `rC`, which the `lea` at `b+33` sets to `r14 + 0x4510c0` with
  `r14 ≤ 0x100010` and the loop keeps (`cb_ind`);
* the session wipe writes at or above `0x5510e1` (`sess_at`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup
open X86.Syntax (Reg)

variable {b : Nat} {rP rC : Reg}

theorem scrubFd_keep (F : Scrub b rP rC) : ∀ pc ∈ scrubPCs b, ∀ {h s w i u es},
    Invariant installed h s w → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem h s w i u es inv sel ip step
  exact scrubFd_keepS F.toSrc pc mem inv inv.sourceFacts sel ip step

theorem constFd_keep (apart : PhaseSaveApart) : ∀ pc ∈ constPCs, ∀ {h s w i u es},
    Invariant installed h s w → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem h s w i u es inv sel ip step x addr
  exact const_stores_frame pc mem inv
    (Pid1Entries.Scrub.inv_of Pid1Entries.walkPremises (scrubLength apart) inv) sel ip step x (fd_below_const addr)

theorem mainLoops_keepFd (apart : Sub.Kept.PhaseSaveApart) : ∀ pc ∈ mainLoopPCs, pc ≠ 0x400699 →
    ∀ {h s w i u es}, Invariant installed h s w → Sub.Kept.Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before) → Control.selected s →
      s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
      ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem ne h s w i u es inv _ _ sel ip step
  rcases mainLoopPCs_cases pc mem with m | m | m | m | m | rfl
  · exact scrubFd_keep (scrub_400dca apart) pc m inv sel ip step
  · exact scrubFd_keep (scrub_400edf apart) pc m inv sel ip step
  · exact scrubFd_keep (scrub_40100c apart) pc m inv sel ip step
  · exact scrubFd_keep (scrub_4010ef apart) pc m inv sel ip step
  · exact constFd_keep apart pc m inv sel ip step
  · exact absurd rfl ne

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
