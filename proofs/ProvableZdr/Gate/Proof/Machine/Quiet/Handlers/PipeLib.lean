import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWalk
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! # `PipeKept` for the shared subroutines

Each lemma is walked once and registered as a `hwalk_lemma`, so a handler walk does not unfold
the subroutine in every branch that reaches it. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- A step that leaves the kernel as it found it. -/
private theorem from_reads {k : KernelData} {α : Type} {op : SysM α}
    (reads : ProvableZdr.Gate.Proof.Walk.Reads op) : Walk.From PipeKept k op := by
  intro ctx last v prior ran
  rw [reads ran]
  exact prior

/-- `writeUserBytesEnd` changes the kernel only by `copyToUser` (as in `PipeWalk`). -/
private theorem copyEnd_kept (a bs n full) : Walk.Act PipeKept (writeUserBytesEnd a bs n full) :=
  Walk.Act.of_from fun _ => by
    unfold writeUserBytesEnd
    repeat' first
      | with_reducible exact from_reads (ProvableZdr.Gate.Proof.Walk.Reads.access _ _ _)
      | with_reducible exact from_reads ProvableZdr.Gate.Proof.Walk.Reads.space
      | ((with_reducible refine Walk.From.setKernel ?_);
          exact PipeKept.trans (by assumption) (PipeKept.copyToUser (by assumption)))
      | ((with_reducible refine Walk.From.set _ ?_);
          exact PipeKept.trans (by assumption) (PipeKept.copyToUser (by assumption)))
      | hwalk

/-- `writeUserBytesWithCount` is `writeUserBytesEnd` compared with `.completed`
(lean-x86). -/
theorem pk_writeUserBytesWithCount (a bs n full) :
    Walk.Act PipeKept (writeUserBytesWithCount a bs n full) :=
  Walk.Act.of_from fun _ => by
    unfold writeUserBytesWithCount
    repeat' first
      | with_reducible exact Walk.From.of_act (copyEnd_kept _ _ _ _)
      | hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pk_writeUserBytesWithCount _ _ _ _))

/-- The scalar store: an access check, then `copyToUser` or a failed store. -/
theorem pk_writeUserScalar (n a v) : Walk.Act PipeKept ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n a v) :=
  Walk.Act.of_from fun _ => by
    unfold_writeUserScalar
    repeat' first
      | with_reducible exact from_reads (ProvableZdr.Gate.Proof.Walk.Reads.access _ _ _)
      | ((with_reducible refine Walk.From.setKernel ?_);
          exact PipeKept.trans (by assumption) (PipeKept.copyToUser (by assumption)))
      | hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pk_writeUserScalar _ _ _))

/-- `scatterWithCount` takes the copy count and stores each buffer with `writeUserBytesEnd`
(lean-x86). -/
theorem pk_scatterWithCount (bs bytes n) : Walk.Act PipeKept (Files.scatterWithCount bs bytes n) :=
  Walk.Act.of_from fun _ => by
    unfold Files.scatterWithCount
    repeat' first
      | with_reducible exact Walk.From.of_act (copyEnd_kept _ _ _ _)
      | hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pk_scatterWithCount _ _ _))

/-- The gather only reads: access checks, the address space and the backing. -/
theorem pk_readBuffers (bs n f) : Walk.Act PipeKept (Files.readBuffers bs n f) :=
  Walk.Act.of_from fun _ => by
    unfold Files.readBuffers
    repeat' first
      | with_reducible exact from_reads (ProvableZdr.Gate.Proof.Walk.Reads.access _ _ _)
      | with_reducible exact from_reads ProvableZdr.Gate.Proof.Walk.Reads.space
      | hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pk_readBuffers _ _ _))

theorem pk_gather (bs n) : Walk.Act PipeKept (Socket.Message.gather bs n) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pk_gather _ _))

theorem pk_heldSocket (f) : Walk.Act PipeKept (Socket.heldSocket f) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pk_heldSocket _))

end ProvableZdr.Gate.Proof.Quiet.Handlers
