import ProvableZdr.Gate.Proof.Machine.Fields.MasksExit
import ProvableZdr.Gate.Proof.Machine.Fields.MasksAction

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk

abbrev ExitState (k : KernelData) := Rows k ∧ GateWaits k

namespace ExitState
theorem tables {k u} (h : ExitState k) (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) : ExitState u :=
  ⟨h.1.tables tasks groups,h.2.of_tasks tasks⟩

theorem scheduled {k u} (h : ExitState k) (kept : ScheduleRows.Kept k u) : ExitState u :=
  ⟨h.1.scheduled kept,h.2.of_kept kept.waits⟩

theorem memory {k u} (h : ExitState k) (frame : Procs.MemoryFrame k u) : ExitState u := by
  cases frame; exact h.tables rfl rfl

theorem exiting {k} (h : ExitState k) (tid : Tid) (work : Task.ExitWork) :
    ExitState {k.modifyTask tid (fun t => {t with phase := .exiting work}) with current := none} :=
  ⟨h.1.exiting tid work,(h.2.of_kept (.modifyTask k tid (fun t => {t with phase := .exiting work}) (fun _ _ _ e => by cases e))).of_tasks rfl⟩

private theorem reap {k} (h : ExitState k) (pid : ProcessId) : ExitState (k.reapProcess pid) := by
  refine ⟨h.1.reap pid, ?_⟩
  intro tid task e w hit ph
  simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at hit
  obtain ⟨before,was,eq⟩ := Option.map_eq_some_iff.mp hit
  have old := h.2 tid before e w was
  try dsimp only at eq
  repeat' split at eq
  all_goals subst task
  all_goals first | exact old ph | (cases ph; trivial)

private theorem erase {k} (h : ExitState k) (pid : ProcessId) :
    ExitState {k with processes := k.processes.erase pid} := by
  refine ⟨⟨h.1.mask, ?_⟩,h.2⟩
  intro id t p row group
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at group
  split at group
  · contradiction
  · exact h.1.queue _ _ _ row group

private theorem prepare {k u : KernelData} {pid queue} (h : ExitState k)
    (ran : k.prepareParentNotification pid = .ok (u,queue)) : ExitState u := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact h
        | exact erase h pid
        | (split <;> first | exact h | exact reap h pid))
    | split at ran

theorem finished {k u : KernelData} {pid status notify events} (h : ExitState k)
    (ran : k.finishProcess pid status notify = .ok (u,events)) : ExitState u := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  have marked : ExitState (k.modifyProcess pid fun p => {p with groupExit := some status, leaderExitStatus := some notify}) := by
    refine ⟨⟨h.1.mask, ?_⟩,h.2⟩
    intro id t p row group active live
    rw [Procs.process?_modifyProcess] at group
    split at group
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp group
      cases live
    · exact h.1.queue _ _ _ row group active live
  cases run : (k.modifyProcess pid fun p => {p with groupExit := some status, leaderExitStatus := some notify}).prepareParentNotification pid with
  | error err => rw [run] at ran; cases ran
  | ok pair =>
    obtain ⟨v,q⟩ := pair
    have kept := prepare marked run
    rw [run] at ran
    cases q <;> cases ran <;> exact kept.tables rfl rfl

theorem retired {k} (h : ExitState k) (tid : Tid) (pid : ProcessId) : ExitState (VM.retireExitTask k tid pid) := by
  have signal : ExitState (k.retireSignalTarget pid tid) := by
    unfold KernelData.retireSignalTarget
    split <;> first | exact h | exact h.scheduled ((privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows
      ProvableZdr.Gate.Proof.ScheduleRows.modify_group) _ _ _ (fun _ => rfl))
  have leader {v : KernelData} (old : ExitState v) : ExitState (v.rememberLeader pid) := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split <;> first | exact old | exact old.scheduled ((privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows
      ProvableZdr.Gate.Proof.ScheduleRows.modify_group) _ _ _ (fun _ => rfl))
  have drop {v u : KernelData} (old : ExitState v) (eq : u.tasks = v.tasks.erase tid) (groups : u.processes = v.processes) : ExitState u := by
    have before {id t} (hit : u.task? id = some t) : v.task? id = some t := by
      simp only [KernelData.task?,eq,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase] at hit
      split at hit <;> first | contradiction | exact hit
    exact ⟨⟨fun _ _ hit => old.1.mask _ _ (before hit),
      fun _ _ _ hit grp => old.1.queue _ _ _ (before hit) (by simpa only [KernelData.process?, groups] using grp)⟩,
      fun _ _ _ _ hit => old.2 _ _ _ _ (before hit)⟩
  unfold VM.retireExitTask
  split <;> first | exact drop (leader signal) rfl rfl | exact drop signal rfl rfl

end ExitState
end ProvableZdr.Gate.Proof.MaskSteps
