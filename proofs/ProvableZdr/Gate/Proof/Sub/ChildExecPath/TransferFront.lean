import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBuffers

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- A call body started with a measured file table. The property applies
to successful exits and the growth clause identifies the actual caller. -/
structure AtContext (S : KernelData → Prop) (c : Context) (body : SysM Outcome) : Prop where
  ok : ∀ {out last}, body.run c = .ok (out,last) → S last.kernel
  grew : ∀ {id start count rem}, body.run c = .error (.input (.grewStack id start count rem)) → id = 0

/-- Decompose the native read/write prefix, including descriptor lookup and
the buffer check, before applying the operation-specific target frame. -/
macro "parent_transfer" body:ident " using " reads:term "," quiet:term "," leaf:term "," start:term "," targets:term : tactic =>
  `(tactic| (
    constructor
    · intro out last ran
      unfold $body at ran
      have ran := Transfers.run_get_bind ran
      dsimp only at ran
      obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
      cases d with
      | none => cases ran; exact same ▸ $start
      | some d =>
        dsimp only at ran
        have plain := ($targets) table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
        obtain ⟨tested,next,checked,rest⟩ := run_bind_ok ran
        have src := (($reads) _ d _ _ checked).trans same
        cases tested with
        | error v => cases rest; exact src ▸ $start
        | ok acc => exact (($leaf) $start d plain space _ _ acc).ok (src ▸ $start) rest
    · intro id a n rem fail
      unfold $body at fail
      have fail := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
        ProvableZdr.Gate.Proof.PrefixTransfers.run_get_bind_error) fail
      dsimp only at fail
      obtain ⟨table,space,d,mid,found,same,fail⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
        ProvableZdr.Gate.Proof.PrefixTransfers.front_error) fail
      cases d with
      | none => cases fail
      | some d =>
        dsimp only at fail
        obtain ⟨tested,next,checked,rest⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
          ProvableZdr.Gate.Proof.PrefixTransfers.check_no_grew) (($reads) _ d _ _) (($quiet) _ d _ _) fail
        have plain := ($targets) table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
        cases tested with
        | error => cases rest
        | ok acc => exact (($leaf) $start d plain space _ _ acc).grew (checked.trans same ▸ $start) rest))

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
