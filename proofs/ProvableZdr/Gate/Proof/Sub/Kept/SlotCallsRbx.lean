import ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlot

/-! # `SlotCallsApart` from the output spill

`ioctlRbx`: the NSM ioctl wrapper `0x4000e0` has the single caller `0x402efc`, so at its
`SYSCALL` `0x4000f6` PID 1 is on `Session.rbxRow`'s span `0x4000e0 .. 0x4000f8` at chain
`[0x402efc]`, and `rbx = 0x44e040` there (`Session.rbx_at`). With it, `pendingCall_slot` and
`blocked_slot` give premise (c) of `ChildSlot`, `SlotCallsApart`, from the one remaining operand
fact `OutputSpill`. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls CallSetup Census Census.Prov
open Pid1Prov X86Proofs

/-- RBX at the NSM ioctl `SYSCALL` is the session base. -/
theorem ioctlRbx : IoctlRbx := by
  intro h s w inv src on pc
  let b := (0x4000f6, Wrappers.pre4000f6)
  obtain ⟨_, ⟨f, top, _, source, _, _⟩, _⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.extra.transfers
      src.prefixMachine on (by rw [pc]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x402efc] := by decide +kernel
  have loc : f.edge.before.RIP = 0x402efc :=
    BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  have chain : [0x402efc] <+: callSites h := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp top
    unfold callSites
    rw [ht, List.map_cons, loc]
    exact ⟨_, rfl⟩
  have n : s.RIP.toNat = 0x4000f6 := by rw [pc]; rfl
  exact Session.rbx_at _ (Nat.le_refl _) inv (Pid1Entries.Phase.ctxOf s)
    (Pid1Entries.Phase.here_of on) ⟨⟨0x4000e0, 0x4000f8, [0x402efc]⟩, by decide +kernel,
      by show 0x4000e0 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x4000f8; omega, chain⟩

/-- (c) of `ChildSlot` from the output read's spill word. -/
theorem slotCallsApart_of (spill : OutputSpill) : SlotCallsApart := by
  intro h s w inv _ _
  have src := inv.sourceFacts
  exact ⟨fun call => pendingCall_slot ⟨ioctlRbx, spill⟩ inv src call,
    fun _ _ _ found phase => blocked_slot ⟨ioctlRbx, spill⟩ inv src found phase⟩

end ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
