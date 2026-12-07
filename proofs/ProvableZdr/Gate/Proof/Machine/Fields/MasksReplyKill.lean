import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplySimple
import ProvableZdr.Gate.Contracts.Sink.Kill

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem wake_rows {k w : KernelData} {pid tid sig recipient} (m : Rows k)
    (woke : k.wakeForSignal pid tid sig = (w,recipient)) : Rows w := by
  have flag (k : KernelData) (t : Tid) (m : Rows k) :
      Rows (k.modifyTask t fun task => {task with sharedSignalWake := true}) :=
    m.modify t _ (fun _ _ => ⟨id,id,fun _ _ mem _ => mem⟩)
  unfold KernelData.wakeForSignal at woke
  dsimp only [Id.run,pure,bind] at woke
  repeat' split at woke
  all_goals cases woke
  all_goals first
    | exact m
    | exact flag _ _ m
    | exact flag _ _ (m.scheduled ((privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows
        ProvableZdr.Gate.Proof.ScheduleRows.modify_group) _ _ _ (fun _ => rfl)))

private theorem wake_none {k w : KernelData} {pid tid sig}
    (woke : k.wakeForSignal pid tid sig = (w,none)) : w = k := by
  unfold KernelData.wakeForSignal at woke
  dsimp only [Id.run,pure,bind] at woke
  repeat' split at woke
  all_goals cases woke <;> rfl

private theorem committed {k : KernelData} (m : Rows k) (pid : ProcessId)
    (entries : List Signal.Info) (st : ExitStatus) :
    Rows ((k.modifyProcess pid (fun p => {p with sharedPending := entries})).modifyProcess pid
      (fun p => {p with groupExit := some st})) := by
  refine ⟨m.mask,?_⟩
  intro id t p row group active live
  rw [Procs.process?_modifyProcess] at group
  split at group
  · obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp group
    cases live
  · rename_i ne
    rw [Procs.process?_modifyProcess, ite_eq_right ne] at group
    exact m.queue id t p row group active live

private theorem queue_without {k w : KernelData} {tid : Tid} {p : Process} {recipient}
    (m : Rows k) (leaders : ∀ t task, k.task? t = some task → task.process = t.toProcessId)
    (group : k.process? tid.toProcessId = some p)
    (woke : k.wakeForSignal tid.toProcessId tid Signal.SIGKILL = (w,recipient))
    (absent : recipient = none) (entries : List Signal.Info) :
    Rows (w.modifyProcess tid.toProcessId (fun p => {p with sharedPending := entries})) := by
  subst recipient
  obtain rfl := wake_none woke
  refine ⟨m.mask,?_⟩
  intro id t p row hit active live
  rw [Procs.process?_modifyProcess] at hit
  split at hit
  · rename_i eq
    obtain rfl : tid = id := congrArg ProcessId.leaderTid eq
    have selected := sigkill_recipient_of_active_leader (k := w) row group (leaders _ _ row)
      (m.mask _ _ row) active
    rw [woke] at selected
    contradiction
  · exact m.queue _ _ _ row hit active live

theorem kill_rows {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Rows r.kernel := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected,present,phase⟩ := pendingSyscall_lookup p
  obtain ⟨active,sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl phase) number
  obtain ⟨_,_,tid,_,_,_,_,lo,hi,idArg,groupAt,family,groupFound,_⟩ := active
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [args, idArg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [idNat]
    change tid.val < 2^22 at hi
    omega
  have idInt := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent,lookup,owner,_⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (lookup.symm.trans present)
  have old := Rows.of_fields mi.masks
  obtain ⟨_,facts⟩ := mi.procs
  apply Masked.dispatch old (handler := Kill.execute) rfl _ ran
  intro last out body
  obtain ⟨_, _, changed, _⟩ := Contracts.Sink.kill_child_effect args
    (ctx := {kernel := s.external,answers,cpu := Engine.cpuInfo P}) selected present owner
    (group := tid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
    (by intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega)
    (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) body
  rw [decoded] at changed
  generalize src : s.external = k at changed old facts groupFound
  generalize dst : last.kernel = u at changed ⊢
  cases changed with
  | unchanged => exact old
  | queued q absent => exact queue_without old facts.leaders groupFound (Prod.eta _).symm absent q
  | committed q => exact committed (wake_rows old (Prod.eta _).symm) _ q _
end ProvableZdr.Gate.Proof.MaskSteps
