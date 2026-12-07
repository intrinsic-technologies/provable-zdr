import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadSockets

/-! Scalar and vectored reads preserve the filesystem tree for every descriptor kind. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadTree
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames KernelFrame

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem readvFile {k kernel : KernelData} (hk : Same k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c :
    From Same k (Files.Readv.executeFile d s v c) := by
  unfold Files.Readv.executeFile
  repeat' jwalk
  all_goals
    apply Walk.From.setKernel
    first
      | exact Eq.trans (iovecOffset (k := kernel) (by assumption) _ _ _ _) hk
      | exact Eq.trans (iovec (k := kernel) (by assumption)) hk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact readvFile (by assumption) _ _ _ _)

theorem transferReceive a b c : Walk.Act Same (Socket.Transfer.receive a b c) :=
  Walk.Act.of_from fun _ => by unfold Socket.Transfer.receive; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (transferReceive _ _ _))

theorem transferVectorRead a b c d : Walk.Act Same (Socket.Transfer.vector a b c d false) :=
  Walk.Act.of_from fun _ => by
    unfold Socket.Transfer.vector
    (try simp -zeta only [Bool.false_eq_true, ↓reduceIte])
    repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (transferVectorRead _ _ _ _))

theorem pipeVectorRead a b c d e : Walk.Act Same (Pipe.vector a b c d e false) :=
  Walk.Act.of_from fun _ => by
    unfold Pipe.vector
    (try simp -zeta only [Bool.false_eq_true, ↓reduceIte])
    repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pipeVectorRead _ _ _ _ _))

theorem opsRead {k kernel : KernelData} (hk : Same k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c a :
    From Same k (Files.FileOperations.read d s b c a) := by
  unfold Files.FileOperations.read; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact opsRead (by assumption) _ _ _ _ _)

theorem opsReadv {k kernel : KernelData} (hk : Same k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c :
    From Same k (Files.FileOperations.readv d s v c) := by
  unfold Files.FileOperations.readv; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact opsReadv (by assumption) _ _ _ _)

theorem read a : Walk.Act Same (Files.Read.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Read.execute; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (read _))

theorem readv a : Walk.Act Same (Files.Readv.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Readv.execute; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (readv _))

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadTree
