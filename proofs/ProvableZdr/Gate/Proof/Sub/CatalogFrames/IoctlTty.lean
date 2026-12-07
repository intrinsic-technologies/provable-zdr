import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlTtyA
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlTtyKvmSys
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlTtyKvmVm
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlTtyKvmVcpu

/-! # ioctl (row 16): the tty walk

Each request family is walked in its own declaration (`IoctlTtyA`, `IoctlTtyKvm*`) and registered
as an `hwalk_lemma`; this file walks the descriptor dispatch above them. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem tk_driverIoctl f o r a : Walk.Act TtyKept (DriverFile.ioctl f o r a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tk_driverIoctl _ _ _ _))

set_option maxHeartbeats 8000000 in
theorem tk_fileIoctl {kernel table} (d : Files.DescriptorContext kernel table) r a :
    Walk.Act TtyKept (Files.FileOperations.ioctl d r a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tk_fileIoctl _ _ _))

set_option maxHeartbeats 8000000 in
theorem tk_ioctl a : Walk.Act TtyKept (Ioctl.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
