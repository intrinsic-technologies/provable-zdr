import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlBase

/-! # ioctl (row 16): the tty walk of `KVM_RUN`, by its subroutines -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem tk_entryRead vm a b c d e : Walk.Act TtyKept (Kvm.Run.EntryChoice.read vm a b c d e) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tk_entryRead _ _ _ _ _ _))

set_option maxHeartbeats 8000000 in
theorem tk_runComplete v c :
    Walk.Act TtyKept ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.complete) v c) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tk_runComplete _ _))

set_option maxHeartbeats 8000000 in
theorem tk_applyGuestStores t vm s :
    Walk.Act TtyKept ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.applyGuestStores) t vm s) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (tk_applyGuestStores _ _ _))

set_option maxHeartbeats 8000000 in
theorem tk_runAwaitingInit i v s :
    Walk.Act TtyKept ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.runAwaitingInit) i v s) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (tk_runAwaitingInit _ _ _))

set_option maxHeartbeats 8000000 in
theorem tk_runVcpu i v m :
    Walk.Act TtyKept ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.runVcpu) i v m) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tk_runVcpu _ _ _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
