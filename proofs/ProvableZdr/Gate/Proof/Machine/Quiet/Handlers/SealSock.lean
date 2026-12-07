import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealLib
import ProvableZdr.Gate.Proof.Machine.ChildExecve

/-! # `SealKept` for the socket send paths

Each subroutine is walked once and registered as a `hwalk_lemma`. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem sk_readErrorAnswer (es) : Walk.Act SealKept (readErrorAnswer? es) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "readErrorAnswer?"; with_reducible exact Walk.From.of_act (sk_readErrorAnswer _)))

theorem sk_tkillSend (a b c d) : Walk.Act SealKept (Tkill.send a b c d) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Tkill.send"; with_reducible exact Walk.From.of_act (sk_tkillSend _ _ _ _)))

/-! ## Socket-table updates that may release open descriptions -/

theorem From.sealRelease {k c u : KernelData} (h0 : SealKept k c) (r : OpenRelease c u) :
    Walk.From SealKept k (setKernel u) :=
  Walk.From.setKernel (SealKept.trans' h0 (SealKept.release r))

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "setKernel"; (refine From.sealRelease ?_ (by exact OpenRelease.releaseOpenFileChecked ‹_›); assumption)))

theorem sk_brokenPipe (a b) : Walk.Act SealKept (Socket.Stream.brokenPipe a b) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "brokenPipe"; with_reducible exact Walk.From.of_act (sk_brokenPipe _ _)))

end ProvableZdr.Gate.Proof.Quiet.Handlers
