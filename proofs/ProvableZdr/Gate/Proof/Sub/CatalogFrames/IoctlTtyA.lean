import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlBase

/-! # ioctl (row 16): the tty walks of the tty and NSM requests (a socket ioctl is a gap in the model) -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem tk_tcgets id a : Walk.Act TtyKept (Ioctl.Termios.tcgets id a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem tk_tcsets id a : Walk.Act TtyKept (Ioctl.Termios.tcsets id a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem tk_winsize a : Walk.Act TtyKept (Ioctl.Winsize.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem tk_nsm c a : Walk.Act TtyKept (Nsm.ioctl c a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (tk_tcgets _ _)
    | with_reducible exact Walk.From.of_act (tk_tcsets _ _)
    | with_reducible exact Walk.From.of_act (tk_winsize _)
    | with_reducible exact Walk.From.of_act (tk_nsm _ _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
