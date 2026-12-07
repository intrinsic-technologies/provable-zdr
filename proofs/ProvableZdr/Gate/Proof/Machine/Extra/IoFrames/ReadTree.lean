import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscReadTop
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! Reads may copy into the caller's address space. These copies preserve the filesystem
tree even if a file backing page is shared. The byte-level frame needs a separate page seal. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadTree
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames KernelFrame

def Same (k u : KernelData) : Prop := u.fileSystem = k.fileSystem

instance : Pre Same := ⟨fun _ => rfl, fun ab bc => Eq.trans bc ab⟩

theorem copy {k u : KernelData} {addr bytes} (h : k.copyToUser addr bytes = some u) : Same k u :=
  (Kept.Others.of_stores (StoreEdits.copy h)).fs

private theorem copyIf {k u : KernelData} {p : Prop} [Decidable p] {addr bytes}
    (h : (if p then k.copyToUser addr bytes else none) = some u) : Same k u := by
  split at h
  · exact copy h
  · contradiction

theorem iovec {k u : KernelData} {buffers : List Files.Iovec} {bytes : List UInt8}
    (h : Files.writeIovecBytes k buffers bytes = some u) : Same k u := by
  induction buffers generalizing k bytes with
  | nil => cases h; rfl
  | cons b rest ih =>
    cases bytes with
    | nil => cases h; rfl
    | cons x xs =>
      simp only [Files.writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, hu⟩ := h
      exact Eq.trans (ih hu) (copy hm)

theorem copyOffset {k u : KernelData} {addr bytes} (h : k.copyToUser addr bytes = some u)
    (v : BitVec 64) (id : OpenFileId) (f : OpenFile) (n : Nat) :
    Same k (Effect.returning v (u.setOpenFileOffset id f n)).kernel := copy (u := u) h

theorem copyTty {k u : KernelData} {addr bytes} (h : k.copyToUser addr bytes = some u)
    (v : BitVec 64) (id : TtyId) (f : Tty → Tty) :
    Same k (Effect.returning v (u.modifyTty id f)).kernel := copy (u := u) h

theorem iovecOffset {k u : KernelData} {buffers bytes} (h : Files.writeIovecBytes k buffers bytes = some u)
    (v : BitVec 64) (id : OpenFileId) (f : OpenFile) (n : Nat) :
    Same k (Effect.returning v (u.setOpenFileOffset id f n)).kernel := iovec (u := u) h

macro "io_tree_edit" : tactic => `(tactic| first
  | rfl
  | assumption
  | exact copy (by assumption)
  | exact copyIf (by assumption)
  | exact iovec (by assumption)
  | exact (Kept.Others.of_stores (StoreEdits.page (by assumption))).fs
  | exact (Kept.Others.of_stores (StoreEdits.pages _ _ _ _)).fs
  | exact (Kept.Others.of_stores (StoreEdits.failedStore _ _ _)).fs
  | exact (OpenRelease.releaseOpenFilePure _ _).files
  | exact (OpenRelease.releaseOpenFile (by assumption)).files
  | exact (OpenRelease.releaseOpenFileChecked (by assumption)).files
  | exact (OpenRelease.releaseOpenFilesChecked (by assumption)).files
  | exact (OpenRelease.notifyPipe _ _ _).1.files
  | exact (OpenRelease.notifyPipe _ _ _).2.files)

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| first
    | with_reducible exact copyOffset (by assumption) _ _ _ _
    | with_reducible exact copyTty (by assumption) _ _ _
    | with_reducible exact iovecOffset (by assumption) _ _ _ _)

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show Same _ _); unfold Same; first
    | io_tree_edit
    | (repeat' (first | io_tree_edit | split | hunfold_lhs); done)))

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem userScalar n a v : Walk.Act Same ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n a v) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (userScalar _ _ _))

theorem userBytes a bs n full : Walk.Act Same (writeUserBytesWithCount a bs n full) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (userBytes _ _ _ _))

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadTree
