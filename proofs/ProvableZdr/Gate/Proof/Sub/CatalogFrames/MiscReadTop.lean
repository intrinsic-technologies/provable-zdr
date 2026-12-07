import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscReadLeaves

/-! # `read` and `readv` above their targets

The iovec import (`importUserIovecs`, with `copyIovecs`' loop) and the iovec access check change
no kernel. `readv`'s file target copies out from the snapshot
through `writeIovecBytes`, a chain of `copyToUser`s that keeps the ttys, the files, the sealed pages
and the descriptions (`iov_kept`), then sets the offset of the description the snapshot holds.
`FileOperations.read` and `FileOperations.readv` dispatch on the snapshot's description; the
socket arms run `Socket.Transfer.receive`, and `readv`'s vector arms take `false` (no write). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-! ## Readers -/

section Readers
variable {R : KernelData → KernelData → Prop} [Pre R]

set_option maxHeartbeats 2000000 in
theorem from_copyIovecsLoop {k : KernelData} (vector n : Nat) (xs : List Files.Iovec) :
    From R k (Files.copyIovecs.loop vector n xs) := by
  induction n generalizing xs with
  | zero => rw [Files.copyIovecs.loop]; exact From.ret (R := R) _
  | succ n ih =>
    rw [Files.copyIovecs.loop]
    repeat' (first | exact ih _ | exact From.ret (R := R) _ | rwalk)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_copyIovecsLoop _ _ _)

set_option maxHeartbeats 2000000 in
theorem from_checkIovecsAccess {k : KernelData} (access : AddressSpace.Access)
    (buffers : List Files.Iovec) (count : Nat) :
    From R k (Files.checkIovecsAccess access buffers count) := by
  induction buffers generalizing count with
  | nil => unfold Files.checkIovecsAccess; repeat' (first | exact From.ret (R := R) _ | rwalk)
  | cons b rest ih =>
    unfold Files.checkIovecsAccess
    repeat' (first | exact ih _ | (injections; subst_vars; exact ih _) | exact From.ret (R := R) _ | rwalk)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_checkIovecsAccess _ _ _)

set_option maxHeartbeats 2000000 in
theorem from_importUserIovecs {k : KernelData} (vector : BitVec 64) (count : Nat) :
    From R k (Files.importUserIovecs vector count) := by
  unfold Files.importUserIovecs Files.copyIovecs
  repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_importUserIovecs _ _)

end Readers

/-! ## `writeIovecBytes` -/

theorem iov_kept {k u : KernelData} {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) :
    TtyKept k u ∧ SN k u ∧ u.openFiles = k.openFiles := by
  induction buffers generalizing k bytes with
  | nil =>
    simp only [Files.writeIovecBytes, Option.some.injEq] at h
    subst h
    exact ⟨.refl _, .refl _, rfl⟩
  | cons b rest ih =>
    cases bytes with
    | nil =>
      simp only [Files.writeIovecBytes, Option.some.injEq] at h
      subst h
      exact ⟨.refl _, .refl _, rfl⟩
    | cons x xs =>
      simp only [Files.writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, hu⟩ := h
      obtain ⟨a1, a2, a3⟩ := ih hu
      exact ⟨(TtyKept.copyToUser hm).trans a1, (SN.copyToUser hm).trans a2,
        a3.trans (Kept.Others.of_stores (StoreEdits.copy hm)).openFiles⟩

theorem TtyKept.iovRet {k u : KernelData} {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) (r : BitVec 64) :
    TtyKept k (Syscalls.Effect.returning r u).kernel :=
  (iov_kept h).1

theorem TtyKept.iovThenOffset {k u : KernelData} {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) (r : BitVec 64) (id : OpenFileId)
    (file : OpenFile) (offset : Nat) :
    TtyKept k (Syscalls.Effect.returning r (u.setOpenFileOffset id file offset)).kernel :=
  (iov_kept h).1.trans (TtyKept.same rfl)

theorem SN.iovRet {k u : KernelData} {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) (r : BitVec 64) :
    SN k (Syscalls.Effect.returning r u).kernel :=
  (iov_kept h).2.1

theorem SN.iovThenOffset {k u : KernelData} {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) {id : OpenFileId} {file : OpenFile}
    (present : k.openFiles.openFiles.get? id = some file) (r : BitVec 64) (offset : Nat) :
    SN k (Syscalls.Effect.returning r (u.setOpenFileOffset id file offset)).kernel := by
  obtain ⟨_, sn, files⟩ := iov_kept h
  refine sn.trans (SN.of_files rfl rfl rfl fun free => ?_)
  exact noKvm_setOffset free (by rw [files]; exact present) offset

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); first
    | (exact TtyKept.iovThenOffset (by assumption) _ _ _ _)
    | (exact TtyKept.iovRet (by assumption) _)))

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show SN _ _); first
    | (exact SN.iovThenOffset (by assumption) (Files.DescriptorContext.openFilePresent _) _ _)
    | (exact SN.iovRet (by assumption) _)))

/-! ## `readv`'s file target, from the snapshot -/

set_option maxHeartbeats 4000000 in
theorem from_readvFileTk {k kernel : KernelData} (hk : TtyKept k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c :
    From TtyKept k (Files.Readv.executeFile d s v c) := by
  unfold Files.Readv.executeFile; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_readvFileSn {k kernel : KernelData} (hk : SN k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c :
    From SN k (Files.Readv.executeFile d s v c) := by
  unfold Files.Readv.executeFile; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_readvFileTk (by assumption) _ _ _ _
    | with_reducible exact from_readvFileSn (by assumption) _ _ _ _)

/-! ## Socket transfers -/

set_option maxHeartbeats 4000000 in
theorem tk_transferReceive a b c : Walk.Act TtyKept (Socket.Transfer.receive a b c) :=
  Walk.Act.of_from fun _ => by unfold Socket.Transfer.receive; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_transferReceive a b c : Walk.Act SN (Socket.Transfer.receive a b c) :=
  Walk.Act.of_from fun _ => by unfold Socket.Transfer.receive; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (tk_transferReceive _ _ _)
    | with_reducible exact Walk.From.of_act (sn_transferReceive _ _ _))

set_option maxHeartbeats 4000000 in
theorem tk_transferVectorRead a b c d : Walk.Act TtyKept (Socket.Transfer.vector a b c d false) :=
  Walk.Act.of_from fun _ => by
    unfold Socket.Transfer.vector
    (try simp -zeta only [Bool.false_eq_true, ↓reduceIte])
    repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_transferVectorRead a b c d : Walk.Act SN (Socket.Transfer.vector a b c d false) :=
  Walk.Act.of_from fun _ => by
    unfold Socket.Transfer.vector
    (try simp -zeta only [Bool.false_eq_true, ↓reduceIte])
    repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem tk_pipeVectorRead a b c d e : Walk.Act TtyKept (Pipe.vector a b c d e false) :=
  Walk.Act.of_from fun _ => by
    unfold Pipe.vector
    (try simp -zeta only [Bool.false_eq_true, ↓reduceIte])
    repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_pipeVectorRead a b c d e : Walk.Act SN (Pipe.vector a b c d e false) :=
  Walk.Act.of_from fun _ => by
    unfold Pipe.vector
    (try simp -zeta only [Bool.false_eq_true, ↓reduceIte])
    repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (tk_transferVectorRead _ _ _ _)
    | with_reducible exact Walk.From.of_act (sn_transferVectorRead _ _ _ _)
    | with_reducible exact Walk.From.of_act (tk_pipeVectorRead _ _ _ _ _)
    | with_reducible exact Walk.From.of_act (sn_pipeVectorRead _ _ _ _ _))

/-! ## The dispatch on the snapshot's description -/

set_option maxHeartbeats 4000000 in
theorem from_opsReadTk {k kernel : KernelData} (hk : TtyKept k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c a :
    From TtyKept k (Files.FileOperations.read d s b c a) := by
  unfold Files.FileOperations.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_opsReadSn {k kernel : KernelData} (hk : SN k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c a :
    From SN k (Files.FileOperations.read d s b c a) := by
  unfold Files.FileOperations.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_opsReadvTk {k kernel : KernelData} (hk : TtyKept k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c :
    From TtyKept k (Files.FileOperations.readv d s v c) := by
  unfold Files.FileOperations.readv; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_opsReadvSn {k kernel : KernelData} (hk : SN k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c :
    From SN k (Files.FileOperations.readv d s v c) := by
  unfold Files.FileOperations.readv; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_opsReadTk (by assumption) _ _ _ _ _
    | with_reducible exact from_opsReadSn (by assumption) _ _ _ _ _
    | with_reducible exact from_opsReadvTk (by assumption) _ _ _ _
    | with_reducible exact from_opsReadvSn (by assumption) _ _ _ _)

/-! ## The handlers -/

set_option maxHeartbeats 4000000 in
theorem tk_read a : Walk.Act TtyKept (Files.Read.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Read.execute; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_read a : Walk.Act SN (Files.Read.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Read.execute; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem tk_readv a : Walk.Act TtyKept (Files.Readv.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Readv.execute; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_readv a : Walk.Act SN (Files.Readv.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Readv.execute; repeat' jwalk

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
