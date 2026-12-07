import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser Machine Sub.Kept

/-- The six callers set the dispatch opcode in EDX immediately before entering
the shared record and phase prologues. -/
def opcodeRow : Row where
  anchors := [.at 0x400d40, .at 0x400db6, .at 0x400e3e, .at 0x400e97,
    .at 0x400ec3, .at 0x400fc6]
  live := [⟨0x400d45, 0x400d48, []⟩, ⟨0x400dbb, 0x400dbe, []⟩,
    ⟨0x400e43, 0x400e45, []⟩, ⟨0x400e9a, 0x400e9d, []⟩,
    ⟨0x400ec8, 0x400eca, []⟩, ⟨0x400fcb, 0x400fce, []⟩,
    ⟨0x400014, 0x400020, []⟩, ⟨0x4011a0, 0x4011ba, []⟩,
    ⟨0x4012ad, 0x4012b3, []⟩]
  regs := [.rdx]
  bytes := [(0x4510c8, 0x4514c8)]

def launchRow : Row where
  anchors := [.at 0x400eb5]
  live := [⟨0x400ebc, 0x400ec3, []⟩]
  bytes := [(0x4510c8, 0x4514c8)]

def requestKindRow : Row where
  anchors := [.at 0x400e89]
  live := [⟨0x400e90, 0x400e97, []⟩]
  regs := [.r12]

/-- The successful pipe-setup path. Each shared library routine is restricted
to calls from this path. -/
def pipeRow : Row where
  anchors := [.at 0x4012b3]
  live := [⟨0x402bdf, 0x402c68, []⟩, ⟨0x4066d0, 0x406714, [0x402bfc]⟩,
    ⟨0x400100, 0x400117, [0x402c16]⟩, ⟨0x400100, 0x400117, [0x402c2e]⟩,
    ⟨0x400100, 0x400117, [0x402c3f]⟩, ⟨0x4066d0, 0x406714, [0x402c62]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem opcodeClosed : opcodeRow.closed = true := by kept_closed opcodeRow
theorem launchClosed : launchRow.closed = true := by kept_closed launchRow
theorem requestKindClosed : requestKindRow.closed = true := by kept_closed requestKindRow
theorem pipeClosed : pipeRow.closed = true := by kept_closed pipeRow

private theorem opcodeQuiet : ∀ p ∈ opcodeRow.live, CallMisses opcodeRow p := by
  intro p hp
  simp only [opcodeRow, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)

theorem opcodeHolds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    opcodeRow.Holds h s :=
  Row.holds_src _ opcodeClosed (fun _ m => nomatch m) opcodeQuiet (fun _ m => nomatch m) inv src

theorem launchHolds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    launchRow.Holds h s := by
  apply Row.holds_src _ launchClosed (fun _ m => nomatch m) _ (fun _ m => nomatch m) inv src
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)

theorem kindHolds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    requestKindRow.Holds h s :=
  Row.holds_regs_src _ requestKindClosed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv src

theorem pipeHolds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    pipeRow.Holds h s :=
  Row.holds_regs_src _ pipeClosed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv src

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
