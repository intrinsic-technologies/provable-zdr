import ProvableZdr.Gate.Proof.Sub.KfChild.SigPending
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigPlain
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigKill
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyKill
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

/-! # A call by PID 1 keeps the child rows

For each of PID 1's sixteen numbers the handler keeps every quiet row other than PID 1's
(`KeepsExcept pid1`), or there is no other row (`fork`, where PID 1 is alone):

* a `KfSigkill` handler `SigStep` (`SigPlain.lean`; `read`, `write`, `ioctl` and `wait4` from
  `SigPending`); `socket`'s arguments from the measured registers;
* `clock_gettime` (228) for any clock: the cpu-time accounting changes only process cpu fields
  and the caller's `processCpuSample` (`clock_rows`);
* `kill` (62): `KillQx` from `kill_child_effect_qx`. With no recipient the shared queue changes
  only; a committed `SIGKILL` wakes tasks of the decided group (`killBlock`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.KfSigkill

/-- A process update that leaves an undecided group undecided only if it was. -/
theorem RowFrame.modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (live : ∀ p, (f p).groupExit = none → p.groupExit = none) :
    RowFrame k (k.modifyProcess pid f) := by
  refine ⟨fun q t found => ⟨t, found, rfl, rfl, rfl⟩, fun x p found gl => ?_⟩
  rw [SigStep.process?_modifyProcess'] at found
  split at found
  · rename_i same
    subst same
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨old, was, live old gl⟩
  · exact ⟨p, found, gl⟩

/-- `clock_gettime` (228), for any clock id. -/
theorem clock_rows {k : KernelData} {raw answers cpu r}
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : RowFrame k r.kernel := by
  have which : catalog.lookup 228 = some (Handler.returning fun raw =>
    growingStacks (Time.ClockGettime.execute (.decode raw))) := rfl
  obtain ⟨_, _, _, _, body, _, sweep, final⟩ := Files.dispatch_return which ran
  rw [final]
  apply RowFrame.trans _ (RowFrame.of_tables (Files.driver_tasks sweep) (Files.driver_processes sweep))
  refine Installs.retry_fields (P := RowFrame k) (Q := RowFrame k)
    (fun g a b c d e h => h.trans (RowFrame.of_tables (ProvableZdr.Gate.Proof.Quiet.grow g a b c d e).tasks
      (ProvableZdr.Gate.Proof.Quiet.grow g a b c d e).processes)) ?_ (.refl _) body
  apply Procs.clock_body_preserves
  · intro g u h frame
    cases frame
    exact h.trans (RowFrame.of_tables rfl rfl)
  · intro g pid f h staged _
    refine h.trans (RowFrame.modifyProcess g pid f (fun p live => ?_))
    cases ge : p.groupExit with
    | none => rfl
    | some st =>
      have := (staged p).groupExit (by simp [ge])
      simp [live] at this
  · intro v ctx last value h ran
    obtain ⟨_, _, _, found, kernel⟩ := Contracts.Attempt.modifyCurrentTask_run ran
    rw [kernel]
    exact h.trans (RowFrame.setTask found _ rfl rfl rfl)

/-- `KillQx` keeps every row other than PID 1's. -/
theorem killQ_keeps {k u : KernelData} {group : ProcessId} {tid : Tid}
    (effect : KillQx k group tid u) (groupFound : (k.process? group).isSome = true) :
    KeepsExcept pid1 k u := by
  have wp := wake_parts k group tid Signal.SIGKILL
  cases effect with
  | unchanged => exact .refl _ _
  | queued q hq fresh noRecipient =>
    have woke : k.wakeForSignal group tid Signal.SIGKILL =
        ((k.wakeForSignal group tid Signal.SIGKILL).1, none) := Prod.ext rfl noRecipient
    have same := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyKill
      ProvableZdr.Gate.Proof.MaskSteps.wake_none) woke
    rw [same]
    exact .of_frame (RowFrame.modifyProcess _ _ _ (fun _ live => live))
  | committed q hq fresh =>
    -- Copy of `KfSigkill.kill_q_sig`'s committed branch.
    refine .of_sig (killBlock (owner := pid1) (pid := group) (fun x => wp.1 x)
      (fun x t found wk => wp.2.1 x t found wk) ?_ ?_ ?_ groupFound)
    · intro x ne
      rw [SigStep.process?_modifyProcess', if_neg (Ne.symm ne), SigStep.process?_modifyProcess',
        if_neg (Ne.symm ne)]
      exact wp.2.2 x
    · intro p found
      rw [SigStep.process?_modifyProcess', if_pos rfl] at found
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [SigStep.process?_modifyProcess', if_pos rfl] at ha
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ha
      have view := wp.2.2 group
      rw [hw] at view
      cases hk : k.process? group with
      | none => simp [hk] at view
      | some old =>
        rw [hk] at view
        simp only [Option.map_some, Option.some.injEq, processSignalView, Prod.mk.injEq] at view
        refine ⟨old, rfl, fun i mem => ?_, view.2.2, fresh old hk, _, rfl, SigStep.kill_range⟩
        rcases hq i mem with ⟨p0, h0, m⟩ | n
        · rw [hk] at h0; cases h0; exact .inl m
        · exact .inr n
    · rw [SigStep.process?_modifyProcess', if_pos rfl, Option.isSome_map, SigStep.process?_modifyProcess',
        if_pos rfl, Option.isSome_map]
      have := congrArg Option.isSome (wp.2.2 group)
      simpa only [Option.isSome_map] using this

/-- PID 1's `kill` (62) keeps the child rows (decoding as in `MaskSteps.kill_rows`). -/
theorem kill_keeps {h s w answers r} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1)
    (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers
      (Engine.cpuInfo P) = .ok r) :
    KeepsExcept pid1 s.external r.kernel := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected, present, phase⟩ := pendingSyscall_lookup p
  obtain ⟨active, sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl phase) number
  obtain ⟨_, _, tid, _, _, _, _, lo, hi, idArg, groupAt, family, groupFound, _⟩ := active
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [args, idArg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [idNat]
    change tid.val < 2^22 at hi
    omega
  have idInt := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent, lookup, owner, _⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (lookup.symm.trans present)
  refine (Walk.dispatch_rel (R := KeepsExcept pid1 s.external) (post := fun _ => True)
    (handler := Kill.execute) rfl (fun body => ⟨?_, trivial⟩)
    (fun old quiet => old.trans (.of_frame (RowFrame.of_tables quiet.tasks quiet.processes))) ran).1
  obtain ⟨_, _, effect, _⟩ := kill_child_effect_qx args selected present owner
    (group := tid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
    (by intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega)
    (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt, idNat]; omega) (by rw [idInt, idNat]; exact_mod_cast hi) body
  exact killQ_keeps effect (by rw [groupFound]; rfl)

/-- A handler run for PID 1 keeps the child rows, or PID 1 is the only task (`fork`). -/
theorem pid1_handler_keeps {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pending : SigPending) (call : KernelData.PendingSyscall s.external pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    KeepsExcept pid1 s.external r.kernel ∨ ∀ q t, s.external.task? q = some t → q = pid1 := by
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, facts⟩ := mi.procs
  have listed := registers.1.allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (pending.handler_0_sig cur ready mi.sockets
      (KernelFrame.callerTargets mi call) ran))
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (pending.handler_1_sig cur ready mi.sockets
      (KernelFrame.callerTargets mi call) ran))
  · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_2_sig cur ran))
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_3_sig mi.sockets cur ran))
  · rw [show Engine.syscallNumber call.entry.context = 9 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_9_sig cur ran))
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := KernelFrame.ioctlSite mi call nr
    rw [nr] at ran
    exact .inl (.of_sig (pending.handler_16_sig cur ready site ran))
  · rw [show Engine.syscallNumber call.entry.context = 34 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_34_sig cur ran))
  · obtain ⟨family, kind, protocol⟩ := registers.1.socket n
    rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_41_sig family kind protocol cur ran))
  · rw [show Engine.syscallNumber call.entry.context = 42 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_42_sig mi.sockets cur ran))
  · have domain := facts.fork call pend (BitVec.eq_of_toNat_eq n)
    refine .inr fun q t got => ?_
    rcases domain.task q (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got))
      with one | none_
    · exact one
    · cases none_
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (pending.handler_61_sig cur (zombiesGone_of_facts facts) ran))
  · rw [show Engine.syscallNumber call.entry.context = 62 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (kill_keeps inv call n ran)
  · rw [show Engine.syscallNumber call.entry.context = 228 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_frame (clock_rows ran))
  · rw [show Engine.syscallNumber call.entry.context = 230 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_230_sig cur ran))
  · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_293_sig cur ran))
  · rw [show Engine.syscallNumber call.entry.context = 318 from BitVec.eq_of_toNat_eq n] at ran
    exact .inl (.of_sig (handler_318_sig cur ran))

end ProvableZdr.Gate.Proof.Sub.KfChild
