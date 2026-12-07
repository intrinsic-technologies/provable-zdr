import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepPipes

/-! # The two physical facts behind the preparation outcome at the clock call

Both are stated at a single selected PID-1 source, so that the no-child join and the main proof's
`forkMonitor_at_requestSpill_of_table` (`Pid1Prov/PrepSpillHistory.lean`) can instantiate them
at the edges they already have.

* `PrepFlagAtRead` (F1): at the CONFIG read 0x4036ab that begins the clock call, a nonzero R13B
  means the active attempt recorded a preparation error. This feeds the preparation-failed
  reply. (The converse, which would give the main proof's open `ActiveSetupPassed`, is not needed here.)
* `ReplyOffsetAtSpill` (F2): at the CONFIG-pointer spill 0x402bdf, the reply-offset word
  CONFIG+0x30 = 0x44e038 still holds 500200, the value boot stored at 0x400b15. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser X86Proofs

/-- F1: a set preparation error byte at the clock call's CONFIG read means the monitor's flag is
set. -/
def PrepFlagAtRead : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x4036ab → Launch.StartingPost h →
    ∀ i q, (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
      (s.regValue .r13).extractLsb' 0 8 ≠ 0 → q.setupFailed = true

/-- F2: the configured reply offset at the CONFIG-pointer spill is the boot value. -/
def ReplyOffsetAtSpill : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x402bdf → memLoad s.external 0x44e038 64 = 500200

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
