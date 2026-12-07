import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadTree

/-! The descriptor-specific scalar read actions preserve the filesystem tree. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadTree
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames KernelFrame

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem eventfdRead a b c d e : Walk.Act Same (Eventfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Eventfd.read; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (eventfdRead _ _ _ _ _))

theorem timerfdRead a b c d e : Walk.Act Same (Timerfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Timerfd.read; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (timerfdRead _ _ _ _ _))

theorem pipeRead a b c d e : Walk.Act Same (Pipe.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Pipe.read; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pipeRead _ _ _ _ _))

theorem readFile {k kernel : KernelData} (hk : Same k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c : From Same k (Files.Read.executeFile d s b c) := by
  unfold Files.Read.executeFile; repeat' jwalk
  all_goals
    apply Walk.From.setKernel
    exact Eq.trans (copyOffset (k := kernel) (by assumption) _ _ _ _) hk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact readFile (by assumption) _ _ _ _)

theorem readTty {k kernel : KernelData} (hk : Same k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) t h a s b c :
    From Same k (Files.Read.executeTty d t h a s b c) := by
  unfold Files.Read.executeTty; repeat' jwalk
  all_goals
    apply Walk.From.setKernel
    exact Eq.trans (copyTty (k := kernel) (by assumption) _ _ _) hk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact readTty (by assumption) _ _ _ _ _ _ _)

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadTree
