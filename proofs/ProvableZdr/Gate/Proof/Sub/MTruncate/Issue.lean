import ProvableZdr.Gate.Proof.Sub.MTruncate.Gone
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitGone
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitTerminal
import ProvableZdr.Gate.Census.Prov.WrapperHistory
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Census.Prov.CleanupFrames

/-! The truncating open's issue, and the exact target of a resumed wait.

A completed PID-1 open with flags `0x80201` was issued by the instruction that introduced its
saved entry. The flags single out the wrapper at `0x4003e6` among the four open sites. While
the entry is saved, no PID-1 call records a value, so the outstanding child is the same at the
issue as at the reply. At the issue state, `TruncateIssueFailed` (the child-slot invariant at
`gate_cleanup`) gives the earlier failed wait on the child.

A resumed PID-1 `wait4` is blocked on the PID its first argument names, with no options
(`KernelStop.waitArgs`). `Pid1NoStaleWait` rules out a stale target.

Neither this module nor its imports use `Machine.Extra` or the invariant's `sourceFacts`. The
archived facts come in as hypotheses, which the history induction supplies. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- **Routed, as stated in `Sub/PhaseWindows/ChildOutcome.lean`.** PID 1 is never blocked on a
stale exact-PID wait. -/
def Pid1NoStaleWait : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
    ∀ (t : Task) (entry : SyscallEntry) (addr usage : BitVec 64), s.external.task? pid1 = some t →
      t.phase ≠ .blocked entry (.child .stalePid addr usage)

end ProvableZdr.Gate.Proof.Sub.MTruncate
