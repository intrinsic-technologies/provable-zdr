import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillComplete
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedReply

/-! # `KillKeep` through a child start

The analogue of `PubStart.start_pub`: the TID store keeps the task and group tables
(`StartFields.tables`), the starting task enters user mode (a live task stays live), then delivery
(`deliver_killKeep`). The groups are the source's, so `SigkillDfl` at the source gives `KillDefault`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- A task update that is a `TaskStep` on the row it finds. -/
theorem RowFrame.modifyTask_at {k : KernelData} {t q : Tid} (f : Task → Task)
    (step : ∀ x, k.task? q = some x → TaskStep x (f x)) : RowFrame k (k.modifyTask q f) t where
  task x hit := by
    rw [task?_modifyTask] at hit
    split at hit
    · rename_i eq
      subst eq
      obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨y, was, step y was⟩
    · exact ⟨x, hit, .refl x⟩
  group _ _ _ := rfl

theorem start_kill {s u : KernelState} {t tid : Tid} {task : Task} {ctx address answers result es}
    (mi : MachineInv s) (dfl : SigkillDfl s.external) (found : s.external.task? t = some task)
    (phase : task.phase = .starting ctx address)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := result.kernel.modifyTask t fun task => {task with phase := .user}} t
      result.events = .next u es) :
    KillKeep s.external u.external tid := by
  obtain ⟨tasks, groups⟩ := StartFields.tables ran
  have old := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have ready : Files.DeliveryReady result.kernel := (Walk.run_action (Walk.cloneStart address) ran).ready old
  have stored : KillAt s.external tid result.kernel := (KillAt.initial mi tid).tables tasks groups
  have hit : result.kernel.task? t = some task := by simpa only [KernelData.task?, tasks] using found
  have entered : KillAt s.external tid (result.kernel.modifyTask t fun task => {task with phase := .user}) :=
    stored.frame (RowFrame.modifyTask_at _ (fun x got => by
      rw [hit] at got
      cases got
      exact ⟨rfl, rfl, fun _ => ⟨by simp [Task.exitWork, phase], id⟩⟩))
  obtain ⟨_, facts⟩ := mi.procs
  have leaders : Procs.TaskLeaders (result.kernel.modifyTask t fun task => {task with phase := .user}) := by
    intro id x got
    rw [task?_modifyTask] at got
    split at got
    · rename_i eq
      subst eq
      obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp got
      exact facts.leaders _ y (by simpa only [KernelData.task?, tasks] using was)
    · exact facts.leaders id x (by simpa only [KernelData.task?, tasks] using got)
  have dflE : KillDefault (result.kernel.modifyTask t fun task => {task with phase := .user}) tid := by
    intro p hp
    change result.kernel.process? _ = some p at hp
    exact dfl _ p (by simpa only [KernelData.process?, groups] using hp)
  exact entered.keep.trans (deliver_killKeep
    (ready_modifyTask ready t (fun task => {task with phase := .user}) (fun _ => rfl))
    leaders entered.unblocked dflE done_)

end ProvableZdr.Gate.Proof.KfSigkill
