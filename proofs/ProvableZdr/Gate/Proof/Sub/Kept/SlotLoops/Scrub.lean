import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Steps
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSrc

/-! # The `%r14`-byte scrubs of `[0x4510c0, 0x4510c0 + r14)` (slot loops)

`gate_main` zeroes the request body four times with the same code, at the bases
`b = 0x400dca, 0x400edf, 0x40100c, 0x4010ef` (pointer `rP`, counter and end `rC`):

```
b+0   mov %r14,rC              b+27  cmp $8,%r14d
b+3   mov $0x4510c0,rP         b+31  jb b+80
b+10  and $7,rC                b+33  lea 0x4510c0(%r14),rC
b+14  je b+27                  b+40 .. b+67  movb $0,k(rP)   (k = 0 .. 7)
b+16  movb $0,(rP)             b+71  add $8,rP
b+19  inc rP                   b+75  cmp rC,rP
b+22  dec rC                   b+78  jne b+40
b+25  jne b+16
```

Three register rows of the kept-since engine carry the loop invariants:
* `rowA` (live `b+16`, anchors the two jcc into it): `rP + rC = 0x4510c0 + r14 % 8`,
  `1 ≤ rC ≤ r14 % 8` (`IA`);
* `rowB` (live `b+27 .. b+31`, the same anchors): `rP = 0x4510c0 + r14 % 8` (`IB`);
* `rowC` (live `b+40 .. b+67`, anchors the `lea` and the back jcc): `0x4510c0 ≤ rP`,
  `rP + 8 ≤ rC`, `8 ∣ rC - rP` (`IC`).
The stay clause of a row fixes the direction of a jcc anchor (its other exit is off the row); the
flags at a jcc come from the instruction before it (`prev_step`), and so do the registers before an
`inc`, `dec`, `add`. At a back-edge anchor the chain of previous instructions ends at a strictly
earlier live position, so `IA` and `IC` follow by induction on the history length.
`r14 ≤ 0x100010` at `b` (`Scrub.bound`, from `Sub.Kept.r14_le_of_bound`) keeps `lea` from
wrapping. Every store
then writes at or above `0x4510c0`, below `2^64`: it misses `ACTIVE` and the child slot.

The instance facts (rows closed, the single steps, the stores of the write census) are the fields
of `Scrub b rP rC`; `SlotLoops/ScrubSites.lean` proves them for the four bases. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup
open X86.Syntax (Reg)

/-- A register row without bytes or dead spans holds at every reachable state. -/
theorem holds_of {r : Row} (closed : r.closed = true) (nb : r.bytes = []) (nd : r.dead = [])
    {h s w} (inv : Invariant installed h s w) : r.Holds h s :=
  holds_of_src closed nb nd inv inv.sourceFacts

variable {b : Nat} {rP rC : Reg}

theorem loop (F : Scrub b rP rC) {h t w} (inv : Invariant installed h t w)
    (sel : Control.selected t) (ip : t.RIP.toNat = b + 78) :
    ∃ (pre : List Edge) (x : Edge) (w3 : Cursor), pre.length < h.length ∧
      Invariant installed pre x.before w3 ∧
      Control.selected x.before ∧ x.before.RIP.toNat = b + 67 ∧
      t.regValue rP = x.before.regValue rP + 8 ∧ t.regValue rC = x.before.regValue rC ∧
      (StatusFlags.ofRFLAGS t.RFLAGS).ZF =
        (x.before.regValue rP + 8 - x.before.regValue rC == 0) := by
  obtain ⟨pre, x, w0, lt, prior, _, active, pc, v0, v1, v2⟩ := loopS F.toSrc inv inv.sourceFacts sel ip
  exact ⟨pre, x, w0, lt, prior, active, pc, v0, v1, v2⟩

theorem a_at (F : Scrub b rP rC) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s)
    (ip : s.RIP.toNat = b + 16) : IA rP rC s.regValue := by
  exact a_atS F.toSrc inv inv.sourceFacts sel ip

theorem b_at (F : Scrub b rP rC) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s)
    (lo : b + 27 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ b + 31) : IB rP s.regValue := by
  exact b_atS F.toSrc inv inv.sourceFacts sel lo hi

theorem c_at (F : Scrub b rP rC) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s)
    (lo : b + 40 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ b + 67) : IC rP rC s.regValue := by
  exact c_atS F.toSrc inv inv.sourceFacts sel lo hi

theorem scrub_keep (F : Scrub b rP rC) : ∀ pc ∈ scrubPCs b, ∀ {h s w i u es},
    Invariant installed h s w → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem h s w i u es inv sel ip step
  exact scrub_keepS F.toSrc pc mem inv inv.sourceFacts sel ip step

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
