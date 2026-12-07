import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealWalk

/-! # `SealKept` for the shared subroutines

Each lemma is walked once and registered as a `hwalk_lemma`, so a handler walk does not unfold
the subroutine in every branch that reaches it. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem sk_checkIovecsAccess (a : AddressSpace.Access) (bs : List Files.Iovec) (n : Nat) :
    Walk.Act SealKept (Files.checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil =>
    refine Walk.Act.of_from (R := SealKept) fun _ => ?_
    rw [Files.checkIovecsAccess]; exact Walk.From.ret _
  | cons b rest ih =>
    refine Walk.Act.of_from (R := SealKept) fun _ => ?_
    cases n with
    | zero =>
      rw [Files.checkIovecsAccess]
      · exact Walk.From.ret _
      all_goals intro h; simp at h
    | succ n =>
      rw [Files.checkIovecsAccess]
      · exact Walk.From.seq (From.ofReads (ProvableZdr.Gate.Proof.Walk.Reads.access _ _ _))
          (fun _ => Walk.From.of_act (ih _))
      all_goals intro h; simp at h
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "checkIovecsAccess"; with_reducible exact Walk.From.of_act (sk_checkIovecsAccess _ _ _)))

theorem sk_readBuffers (bs n f) : Walk.Act SealKept (Files.readBuffers bs n f) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "readBuffers"; with_reducible exact Walk.From.of_act (sk_readBuffers _ _ _)))

theorem sk_gather (bs n) : Walk.Act SealKept (Socket.Message.gather bs n) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Message.gather"; with_reducible exact Walk.From.of_act (sk_gather _ _)))

theorem sk_heldSocket (f) : Walk.Act SealKept (Socket.heldSocket f) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "heldSocket"; with_reducible exact Walk.From.of_act (sk_heldSocket _)))

theorem sk_networkEmit (i o) : Walk.Act SealKept (Socket.Network.emit i o) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Network.emit"; with_reducible exact Walk.From.of_act (sk_networkEmit _ _)))

theorem sk_block (w) : Walk.Act SealKept (block w) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "block"; with_reducible exact Walk.From.of_act (sk_block _)))

end ProvableZdr.Gate.Proof.Quiet.Handlers
