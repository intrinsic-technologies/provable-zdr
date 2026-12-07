import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveWalk
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscReadTop

/-! # `read` and `readv` keep `PipeFrame`

The walks of `MiscReadLeaves`/`MiscReadTop` for `PipeFrame`. A pipe read replaces
the pipe's queue (`insertPipe` on a pipe the kernel holds), an eventfd or timerfd read replaces
its description's target by another of the same kind, and the file targets copy out from the
snapshot and set the offset of a description the snapshot holds. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

namespace PipeFrame
variable {k u : KernelData}

theorem copyThenTty {addr : Nat} {bytes : List UInt8} (copied : k.copyToUser addr bytes = some u)
    (res : BitVec 64) (id : TtyId) (f : Tty → Tty) :
    PipeFrame k (Syscalls.Effect.returning res (u.modifyTty id f)).kernel :=
  (copyToUser copied).trans same

theorem iov {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) : PipeFrame k u := by
  induction buffers generalizing k bytes with
  | nil =>
    simp only [Files.writeIovecBytes, Option.some.injEq] at h
    subst h
    exact refl _
  | cons b rest ih =>
    cases bytes with
    | nil =>
      simp only [Files.writeIovecBytes, Option.some.injEq] at h
      subst h
      exact refl _
    | cons x xs =>
      simp only [Files.writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, hu⟩ := h
      exact (copyToUser hm).trans (ih hu)

theorem iovRet {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) (r : BitVec 64) :
    PipeFrame k (Syscalls.Effect.returning r u).kernel :=
  iov h

theorem iovThenOffset {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) {id : OpenFileId} {file : OpenFile}
    (present : k.openFiles.openFiles.get? id = some file) (r : BitVec 64) (offset : Nat) :
    PipeFrame k (Syscalls.Effect.returning r (u.setOpenFileOffset id file offset)).kernel :=
  (iov h).trans (setOpenFileOffset (by rw [(iov_kept h).2.2]; exact present) offset)

end PipeFrame

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeFrame _ _); first
    | (exact PipeFrame.copyThenOffsetRet (by assumption) (Files.DescriptorContext.openFilePresent _) _ _)
    | (exact PipeFrame.copyThenTty (by assumption) _ _ _)
    | (exact PipeFrame.copyRet (by assumption) _)
    | (exact PipeFrame.iovThenOffset (by assumption) (Files.DescriptorContext.openFilePresent _) _ _)
    | (exact PipeFrame.iovRet (by assumption) _)))

/-! ## The descriptor's own state -/

set_option maxHeartbeats 4000000 in
theorem pf_eventfdRead a b c d e : Walk.Act PipeFrame (Eventfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Eventfd.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem pf_timerfdRead a b c d e : Walk.Act PipeFrame (Timerfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Timerfd.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem pf_pipeRead a b c d e : Walk.Act PipeFrame (Pipe.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Pipe.read; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (pf_eventfdRead _ _ _ _ _)
    | with_reducible exact Walk.From.of_act (pf_timerfdRead _ _ _ _ _)
    | with_reducible exact Walk.From.of_act (pf_pipeRead _ _ _ _ _))

/-! ## File and tty targets, from the snapshot -/

set_option maxHeartbeats 4000000 in
theorem from_readFilePf {k kernel : KernelData} (hk : PipeFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c : From PipeFrame k (Files.Read.executeFile d s b c) := by
  unfold Files.Read.executeFile; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_readTtyPf {k kernel : KernelData} (hk : PipeFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) t h a s b c :
    From PipeFrame k (Files.Read.executeTty d t h a s b c) := by
  unfold Files.Read.executeTty; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_readFilePf (by assumption) _ _ _ _
    | with_reducible exact from_readTtyPf (by assumption) _ _ _ _ _ _ _)

/-! ## Socket receives

On main (lean-x86) every socket is AF_VSOCK: a receive is `Vsock.receive`. -/

set_option maxHeartbeats 4000000 in
theorem pf_vsockReceive a : Walk.Act PipeFrame (Socket.Vsock.receive a) :=
  Walk.Act.of_from fun _ => by unfold Socket.Vsock.receive; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pf_vsockReceive _))

/-! ## `readv`'s file target, from the snapshot -/

set_option maxHeartbeats 4000000 in
theorem from_readvFilePf {k kernel : KernelData} (hk : PipeFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c :
    From PipeFrame k (Files.Readv.executeFile d s v c) := by
  unfold Files.Readv.executeFile; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_readvFilePf (by assumption) _ _ _ _)

/-! ## Socket transfers -/

set_option maxHeartbeats 4000000 in
theorem pf_transferReceive a b : Walk.Act PipeFrame (Socket.Transfer.receive a b) :=
  Walk.Act.of_from fun _ => by unfold Socket.Transfer.receive; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pf_transferReceive _ _))

set_option maxHeartbeats 4000000 in
theorem pf_transferVectorRead a b c d : Walk.Act PipeFrame (Socket.Transfer.vector a b c d false) :=
  Walk.Act.of_from fun _ => by
    unfold Socket.Transfer.vector
    (try simp -zeta only [Bool.false_eq_true, ↓reduceIte])
    repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem pf_pipeVectorRead a b c d e : Walk.Act PipeFrame (Pipe.vector a b c d e false) :=
  Walk.Act.of_from fun _ => by
    unfold Pipe.vector
    (try simp -zeta only [Bool.false_eq_true, ↓reduceIte])
    repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (pf_transferVectorRead _ _ _ _)
    | with_reducible exact Walk.From.of_act (pf_pipeVectorRead _ _ _ _ _))

/-! ## The dispatch on the snapshot's description -/

set_option maxHeartbeats 4000000 in
theorem from_opsReadPf {k kernel : KernelData} (hk : PipeFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c a :
    From PipeFrame k (Files.FileOperations.read d s b c a) := by
  unfold Files.FileOperations.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_opsReadvPf {k kernel : KernelData} (hk : PipeFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c :
    From PipeFrame k (Files.FileOperations.readv d s v c) := by
  unfold Files.FileOperations.readv; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_opsReadPf (by assumption) _ _ _ _ _
    | with_reducible exact from_opsReadvPf (by assumption) _ _ _ _)

/-! ## The handlers -/

set_option maxHeartbeats 4000000 in
theorem pf_read a : Walk.Act PipeFrame (Files.Read.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Read.execute; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem pf_readv a : Walk.Act PipeFrame (Files.Readv.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Readv.execute; repeat' jwalk

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
