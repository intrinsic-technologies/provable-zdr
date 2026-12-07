import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlBase

/-! # ioctl (row 16): the files and no-KVM walk of the tty and NSM requests

Each is walked in its own declaration and registered as an `hwalk_lemma`. A socket ioctl is a gap on
lean-x86. `SNk.setStatus` (a description's status rewrite keeps its target) stays a leaf
rule for the walks that set a status. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem snk_tcgets id a : Walk.Act SNk (Ioctl.Termios.tcgets id a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem snk_tcsets id a : Walk.Act SNk (Ioctl.Termios.tcsets id a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem snk_winsize a : Walk.Act SNk (Ioctl.Winsize.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem snk_nsm c a : Walk.Act SNk (Nsm.ioctl c a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

/-- `FIONBIO` sets the status of the socket's description: the description keeps its target,
which is no KVM driver. -/
theorem SNk.setStatus (k : KernelData) (id : OpenFileId) (o : OpenFile) (status : BitVec 32)
    (target : ∀ x, o.target ≠ .driver (.kvm x)) :
    SNk k { k with openFiles := k.openFiles.insert id { o with status } } := by
  refine SNk.of_sn (SN.of_files rfl rfl rfl fun free => ⟨?_, free.vms⟩)
  intro id' file' found x
  simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact target x
  · exact free.files id' file' (by simpa only [Std.TreeMap.get?_eq_getElem?] using found) x

macro_rules
  | `(tactic| hwalk_leaf) =>
    `(tactic| ((with_reducible show SNk _ _); exact SNk.setStatus _ _ _ _ (by assumption)))

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (snk_tcgets _ _)
    | with_reducible exact Walk.From.of_act (snk_tcsets _ _)
    | with_reducible exact Walk.From.of_act (snk_winsize _)
    | with_reducible exact Walk.From.of_act (snk_nsm _ _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
