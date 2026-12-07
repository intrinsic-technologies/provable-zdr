import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvWalk
import ProvableZdr.Gate.Contracts.Reply.CloseEvents

/-! # `close` (3) and `dup2` (33) emit release events only

Each appends the events of `releaseOpenFileChecked` (socket outputs), which hold no exit
(`ResumeOuter.release_noExit`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open LinuxUser.Syscalls.Files
open Contracts.Reply.HandlerEvents

set_option quotPrecheck false
local notation "releaseClean" => privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter
  ProvableZdr.Gate.Proof.KfSigkill.release_noExit

private theorem closeEffect {k t tab fd choice} {out : LinuxUser.Syscalls.Effect} {added}
    (ran : Close.effectE k t (table := tab) fd choice = .ok (out,added)) : NoExits added := by
  cases choice
  obtain ⟨_,_,released⟩ := (privconst% ProvableZdr.Gate.Proof.Files.SocketClose
    ProvableZdr.Gate.Proof.Files.close_effect_release) ran
  exact releaseClean released

private theorem closeBody (args : Close.Arguments) : EvSafe (Close.execute args) := by
  rw [Close.execute_eq]; unfold Close.executeE
  repeat' first
    | (with_reducible refine EvSafe.lift _ _ (fun ⟨x, es⟩ hx => ?_)
       dsimp only
       exact EvSafe.seq (EvSafe.append es (closeEffect hx)) (fun _ => EvSafe.keeps (keepEffect _)))
    | (unfold Close.Choice.read)
    | ev_step

theorem close_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 3 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw => Close.execute (Close.Arguments.decode raw)) rfl
    (EvSafe.returning _ _ (closeBody _)) ran

private theorem replaceEffect {k t tab ceiling shared} {old : DescriptorContext k tab} {replaced newFd closeOnExec}
    {choice : DescriptorReplacement.Choice tab ceiling newFd shared} {out : LinuxUser.Syscalls.Effect} {added}
    (ran : DescriptorReplacement.effectE k t old replaced newFd closeOnExec choice = .ok (out,added)) :
    NoExits added := by
  unfold DescriptorReplacement.effectE at ran
  split at ran
  all_goals first
    | (cases ran; exact NoExits.nil)
    | skip
  all_goals
    unfold DescriptorReplacement.installE at ran
    dsimp only [Bind.bind,Except.bind] at ran
    split at ran <;> try contradiction
    rename_i pair installed
    obtain ⟨_, es⟩ := pair
    cases ran
    split at installed
    · exact releaseClean installed
    · cases installed; exact NoExits.nil

set_option maxHeartbeats 2000000 in
private theorem replaceBody (o n c) : EvSafe (DescriptorReplacement.execute o n c) := by
  rw [DescriptorReplacement.execute_eq]; unfold DescriptorReplacement.executeE
  repeat' first
    | (with_reducible refine EvSafe.lift _ _ (fun ⟨x, es⟩ hx => ?_)
       dsimp only
       exact EvSafe.seq (EvSafe.append es (replaceEffect hx)) (fun _ => EvSafe.keeps (keepEffect _)))
    | (unfold DescriptorReplacement.Choice.read)
    | ev_step

private theorem dup2Body (args : Dup2.Arguments) : EvSafe (Dup2.execute args) := by
  unfold Dup2.execute
  repeat' first
    | with_reducible apply replaceBody
    | ev_step

theorem dup2_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 33 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw => Dup2.execute (Dup2.Arguments.decode raw)) rfl
    (EvSafe.returning _ _ (dup2Body _)) ran

end ProvableZdr.Gate.Proof.KfSigkill
