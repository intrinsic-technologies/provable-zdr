import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsIssue
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Pid1WritesIssue

/-! # `IoctlRbx` from the source facts

`ioctlRbx_src` is `SlotCalls.ioctlRbx` (`SlotCallsRbx.lean`) with `Session.Src.rbx_at`
(`SessionSrc.lean`) in place of `Session.rbx_at`: the NSM ioctl wrapper `0x4000e0` has the
single caller `0x402efc`, so at its `SYSCALL` `0x4000f6` PID 1 is on `Session.rbxRow`'s span
`0x4000e0 .. 0x4000f8` at chain `[0x402efc]`, and `rbx = 0x44e040` there. No row here goes through
`Invariant.sourceFacts`, so this file sits below `Machine/Invariant.lean`, and with it
`InvariantExtra.pid1WriteBounds_at_issue` needs only `OutputSpill`
(`pid1WriteBoundsAtIssue_of_spill`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls CallSetup Census Census.Prov
open Pid1Prov X86Proofs

/-- RBX at the NSM ioctl `SYSCALL` is the session base, from the source facts. -/
theorem ioctlRbx_src : IoctlRbx := by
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
  exact Session.Src.rbx_at _ (Nat.le_refl _) inv src (PhaseSrc.ctxOf s)
    (PhaseSrc.here_of on) ⟨⟨0x4000e0, 0x4000f8, [0x402efc]⟩, by decide +kernel,
      by show 0x4000e0 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x4000f8; omega, chain⟩

end ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls

namespace ProvableZdr.Gate.Proof.Sub.Kept

/-- `InvariantExtra.pid1WriteBounds_at_issue` from the output spill word alone. -/
theorem pid1WriteBoundsAtIssue_of_spill (spill : SlotCalls.OutputSpill) : Pid1WriteBoundsAtIssue :=
  pid1WriteBoundsAtIssue_of ⟨SlotCalls.ioctlRbx_src, spill⟩

end ProvableZdr.Gate.Proof.Sub.Kept
