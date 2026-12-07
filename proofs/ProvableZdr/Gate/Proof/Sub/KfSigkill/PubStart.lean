import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubDeliver
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedReply

/-! # `Rows` through a child start

The analogue of the parent's `start_sig`: the TID store keeps the task and group tables
(`StartFields.tables`), the child enters user mode, then delivery (`deliverSignals_pub`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof.Frame.Publication

theorem start_pub {s u : KernelState} {t : Tid} {task : Task} {ctx address answers result es}
    (mi : MachineInv s) (found : s.external.task? t = some task)
    (phase : task.phase = .starting ctx address)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := result.kernel.modifyTask t fun task => {task with phase := .user}} t
      result.events = .next u es) :
    Rows s.external u.external := by
  obtain ⟨tasks, groups⟩ := StartFields.tables ran
  have old := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have ready : Files.DeliveryReady result.kernel := (Walk.run_action (Walk.cloneStart address) ran).ready old
  have stored : Rows s.external result.kernel := (Rows.initial mi).tables tasks groups
  have entered := rows_modifyTask stored t (fun task => {task with phase := .user}) (fun _ => rfl)
  exact deliverSignals_pub entered
    (ready_modifyTask ready t (fun task => {task with phase := .user}) (fun _ => rfl)) done_

end ProvableZdr.Gate.Proof.KfSigkill
