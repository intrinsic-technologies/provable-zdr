import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Scrub
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ConstCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry

/-! # The session wipe `movb $0, k(%rax)` at `0x401091 .. 0x4010d8` (slot loops)

The record scrub zeroes the session block in strides of 19 bytes from `rax = 0x5510e1`. Its
clause invariant on PID 1's visible context (`Pid1Entries.Scrub.inv_of`, from the walk's main-proof
premises `Pid1Entries.walkPremises` and the body length `Sub.Kept.scrubLength`) gives
`0x5510e1 ≤ rax < 0x554722` at each of the 19 stores, so each writes above `0x5510e0`: it misses
`ACTIVE` and the child slot. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census

theorem sess_at (apart : PhaseSaveApart) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (mem : s.RIP.toNat ∈ constPCs) :
    0x5510e1 ≤ (s.regValue .rax).toNat ∧ (s.regValue .rax).toNat < 0x554722 := by
  exact sess_at_walk (Pid1Entries.Scrub.inv_of Pid1Entries.walkPremises (scrubLength apart) inv) sel mem

theorem const_keep (apart : PhaseSaveApart) : ∀ pc ∈ constPCs, ∀ {h s w i u es},
    Invariant installed h s w → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem h s w i u es inv sel ip step x addr
  exact const_stores_frame pc mem inv
    (Pid1Entries.Scrub.inv_of Pid1Entries.walkPremises (scrubLength apart) inv) sel ip step x (child_below_const addr)

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
