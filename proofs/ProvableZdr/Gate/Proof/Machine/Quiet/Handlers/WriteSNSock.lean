import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealWrite
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SealedNoKvm
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.ExitSN
import ProvableZdr.Gate.Proof.Machine.ChildIoctl

/-! # Socket sends keep `SN`

The subroutine walks of `SealLib`, `SealSock` and `SealSock2` with `SN` (the tree and the file
bytes kept, the pages sealed, no KVM object) for `SealKept`, for `WriteSN`. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Sub.CatalogFrames

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-! ## Shared subroutines (as `SealLib`) -/

theorem snw_checkIovecsAccess (a : AddressSpace.Access) (bs : List Files.Iovec) (n : Nat) :
    Walk.Act SN (Files.checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil =>
    refine Walk.Act.of_from (R := SN) fun _ => ?_
    rw [Files.checkIovecsAccess]; exact Walk.From.ret _
  | cons b rest ih =>
    refine Walk.Act.of_from (R := SN) fun _ => ?_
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
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "checkIovecsAccess"; with_reducible exact Walk.From.of_act (snw_checkIovecsAccess _ _ _)))

theorem snw_readBuffers (bs n f) : Walk.Act SN (Files.readBuffers bs n f) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "readBuffers"; with_reducible exact Walk.From.of_act (snw_readBuffers _ _ _)))

theorem snw_gather (bs n) : Walk.Act SN (Socket.Message.gather bs n) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Message.gather"; with_reducible exact Walk.From.of_act (snw_gather _ _)))

theorem snw_heldSocket (f) : Walk.Act SN (Socket.heldSocket f) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "heldSocket"; with_reducible exact Walk.From.of_act (snw_heldSocket _)))

theorem snw_networkEmit (i o) : Walk.Act SN (Socket.Network.emit i o) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Network.emit"; with_reducible exact Walk.From.of_act (snw_networkEmit _ _)))

theorem snw_block (w) : Walk.Act SN (block w) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "block"; with_reducible exact Walk.From.of_act (snw_block _)))

/-! ## Socket send paths (as `SealSock`) -/

/-- A fatal signal ends the caller's group through the exit edits (`fromSnEdit`). -/
theorem snw_killCaller (pid : ProcessId) (signal : Nat) : Walk.Act SN (SendSignal.killCaller pid signal) :=
  @Walk.Act.of_from SN _ _ _ fun _ => fromSnEdit (fun b => ExitEffects.fatal b _ _)
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "killCaller"; with_reducible exact Walk.From.of_act (snw_killCaller _ _)))

theorem snw_tkillSend (a b c d) : Walk.Act SN (Tkill.send a b c d) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Tkill.send"; with_reducible exact Walk.From.of_act (snw_tkillSend _ _ _ _)))

/-- Socket-table updates that may release open descriptions. -/
theorem From.snRelease {k c u : KernelData} (h0 : SN k c) (r : OpenRelease c u) :
    Walk.From SN k (setKernel u) :=
  Walk.From.setKernel (SN.trans h0 (SN.of_release r))

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "setKernel"; (refine From.snRelease ?_ (by exact OpenRelease.releaseOpenFileChecked ‹_›); assumption)))

theorem snw_brokenPipe (a b) : Walk.Act SN (Socket.Stream.brokenPipe a b) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "brokenPipe"; with_reducible exact Walk.From.of_act (snw_brokenPipe _ _)))

/-! ## Protocol sends and the socket send dispatch (as `SealSock2`) -/

theorem snw_vsockSend (a) : Walk.Act SN (Socket.Vsock.send a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Vsock.send"; with_reducible exact Walk.From.of_act (snw_vsockSend _)))

theorem snw_transferSend (a b) : Walk.Act SN (Socket.Transfer.send a b) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Transfer.send"; with_reducible exact Walk.From.of_act (snw_transferSend _ _)))

theorem snw_transferVector (a b c d) : Walk.Act SN (Socket.Transfer.vector a b c d true) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Socket.Transfer.vector
  simp only [↓reduceIte]
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Transfer.vector"; with_reducible exact Walk.From.of_act (snw_transferVector _ _ _ _)))

end ProvableZdr.Gate.Proof.Quiet.Handlers
