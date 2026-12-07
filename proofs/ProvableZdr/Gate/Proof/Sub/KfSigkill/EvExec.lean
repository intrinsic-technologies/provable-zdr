import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvConnect
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvSignal
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvDeparted
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubWalk
import ProvableZdr.Gate.LinuxLemmas.ExecveTrace

/-! # A child's `execve` (59) emits no exit

The walk of the parent's `PubExec.lean` (a copy of `MaskSteps.Exec.execve_rows`), for the events. The
caller is a child alone in its group (`ChildCases.childApart`), so `execute` reaches `complete`
without the peer schedule (whose notify stage could publish an exit). Up to `complete` the call only
reads (the main proof's `Execs` walk, here with the events). In `complete`: the cleanup keeps the events
(`EvCleanup.cleanup`), the installed image's `setReleased` appends only release outputs (no exit,
`EvDeparted.setReleased`), and a loader death appends `Event.execLoaderDeath` and runs `Exit.fatal` of
the caller's group from a kernel with `Files.DeliveryReady` (the `Departs` chain of `PubExec`), which
keeps the events (`fatal_events`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs
open Contracts.Reply.HandlerEvents

namespace EvExec

local macro "execve_unfold " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve name.getId.eraseMacroScopes)))

theorem keepGetProcess : KeepsEvents getProcess := by repeat' keep_walk

theorem keepModTask (g : Task → Task) : KeepsEvents (modifyCurrentTask g) := by repeat' keep_walk

/-- `complete`'s `ENOMEM` answer only reads. -/
theorem keepAllocationFailed (error : Errno) : KeepsEvents (readIfNext (.error error)) := by
  intro ctx v last ran
  exact congrArg Prod.snd (LinuxLemmas.Execve.Trace.Calm.readIfNext _ ran)

/-! ### `complete` -/

/-- A loader death keeps the events from a kernel with `DeliveryReady`, past its own
`Event.execLoaderDeath`. -/
private theorem fatalEv {ctx last : Context} {file : FileId} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) (old : NoExits ctx.events) : NoExits last.events := by
  revert ran
  execve_unfold LinuxUser.Syscalls.Execve.fatal
  intro ran
  obtain ⟨running, c1, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, _⟩ := run_getCurrentTask gotTask
  rw [eq1] at ran
  obtain ⟨_, c2, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, c3, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  have kept : ScheduleRows.Kept ctx.kernel (ctx.kernel.clearUnkillable running.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.modify_group) _ _ _ (fun _ => rfl)
    · exact .refl _
  have ready3 := (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.Kept.ready)
    kept ready
  rw [fatal_events ready3 ran]
  refine old.append ?_
  intro _ _ mem
  simp at mem

set_option maxHeartbeats 3200000 in
private theorem complete {ctx last : Context} {work : PendingExec} {out : Outcome} {tid : Tid} {task : Task} {entry}
    (ready : Files.DeliveryReady ctx.kernel) (waits : GateWaits ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) (old : NoExits ctx.events) : NoExits last.events := by
  unfold Execve.complete at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by
    simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader, beq_self_eq_true, ite_true] at ran
  obtain ⟨_, c3, set, ran⟩ := run_bind_ok ran
  cases set
  obtain ⟨_, c4, cleaned, ran⟩ := run_bind_ok ran
  have ev4 := EvCleanup.cleanup _ _ _ cleaned
  have start {c : Context}
      (tasks : c.kernel.tasks = ((ctx.kernel.modifyProcess task.process fun p =>
        {p with exitedLeader := none, signalTarget := none}).tasks.erase tid).insert tid {task with threadOrder := 0})
      (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      c4.kernel.current = some tid ∧ c4.kernel.task? tid = some {task with threadOrder := 0} := by
    have lookup (id : Tid) : c.kernel.task? id = if tid = id then some {task with threadOrder := 0}
        else (ctx.kernel.modifyProcess task.process fun p =>
          {p with exitedLeader := none, signalTarget := none}).task? id := by
      simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
        Std.TreeMap.getElem?_erase,tid_compare_eq]
      split <;> rfl
    have atTid : c.kernel.task? tid = some {task with threadOrder := 0} := by simp only [lookup, ite_true]
    have waitsK : GateWaits (ctx.kernel.modifyProcess task.process fun p =>
        {p with exitedLeader := none, signalTarget := none}) := waits.of_tasks rfl
    have waitsC : GateWaits c.kernel := by
      intro id t e w hit ph
      rw [lookup] at hit
      split at hit
      · subst id; cases hit; change task.phase = _ at ph; rw [phase] at ph; cases ph
      · exact waitsK _ _ _ _ hit ph
    have frame := Procs.MemoryFrame.exitCleanup waitsC run
    have eqs {v : KernelData} (frame : Procs.MemoryFrame c.kernel v) :
        v.current = some tid ∧ v.task? tid = some {task with threadOrder := 0} := by
      cases frame; exact ⟨selected, atTid⟩
    exact eqs frame
  obtain ⟨current4,row4⟩ := start rfl rfl cleaned
  have at4 : Departs ctx.kernel c4.kernel := by
    refine Departs.trans ?_ (Walk.Leaves.cleanup _ _ _ cleaned)
    refine (Departs.modifyProcess ctx.kernel task.process
      (fun p => { p with exitedLeader := none, signalTarget := none })
      (fun _ => rfl) (fun _ => rfl)).trans ?_
    exact Departs.retask (ctx.kernel.modifyProcess task.process
      fun p => { p with exitedLeader := none, signalTarget := none }) tid
      { task with threadOrder := 0 } _ _ _ found
      ⟨rfl, rfl, rfl, fun _ pending => pending, fun _ waits => waits, id,
        fun w exiting => ⟨w, exiting⟩⟩ child current
      (fun none => execs_erase_isEmpty _ _ none)
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  have ev5 := keepModTask _ modded
  obtain ⟨tid', task4, cur4, found4, kernel5⟩ := run_modifyCurrentTask modded
  obtain rfl : tid' = tid := Option.some.inj (cur4.symm.trans current4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (found4.symm.trans row4)
  have at5 : Departs ctx.kernel c5.kernel := by
    rw [kernel5]
    exact at4.trans (Departs.setTask _ found4
      ⟨rfl, rfl, rfl, fun _ pending => pending, fun _ waits => waits, fun _ => rfl,
        fun w exiting => ⟨w, exiting⟩⟩ child)
  have ready5 := at5.ready ready
  have old5 : NoExits c5.events := by rw [ev5, ev4]; exact old
  cases work with
  | killed file _ => exact fatalEv ready5 ran old5
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    have old6 : NoExits c6.events := by rw [keepAllocationFailed _ asked]; exact old5
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatalEv (same6 ▸ ready5) ran old6
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      suffices act : EvSafe _ from act ran old6
      repeat' first
        | (with_reducible refine EvSafe.lift _ _ (fun _ _ => ?_))
        | with_reducible exact EvDeparted.setReleased _
        | ev_step

/-! ### `execute` -/

set_option maxHeartbeats 3200000 in
private theorem execute {k0 : KernelData} {tid : Tid} {task : Task} {raw : RawArguments} {entry}
    (ready : Files.DeliveryReady k0) (waits : GateWaits k0)
    (current : k0.current = some tid) (found : k0.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    EvAt (fun g => g = k0) (Execve.execute raw) := by
  have ready1 : Files.DeliveryReady (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have waits1 : GateWaits (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    waits.setTask tid _ (fun e w ph => waits _ _ e w found ph)
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty =
      true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [alone a b was same]
  intro ctx v last held ran old
  rcases LinuxLemmas.Execve.Trace.execute_cases current found peersEmpty held ran with
    ⟨_, _, events, _⟩ | ⟨work, mid, kernelMid, eventsMid, ran⟩
  · rw [events]; exact old
  · have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask,ite_eq_left rfl]
    exact complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
      (kernelMid ▸ ready1) (kernelMid ▸ waits1) (by rw [kernelMid]; exact current) (kernelMid ▸ found1)
      phase child leader ran (eventsMid ▸ old)

end EvExec

open EvExec in
/-- A child's `execve` emits no exit. Site facts from the main proof at the source, as in `execve_pub`. -/
theorem execve_ev {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t) (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : NoExits r.events := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ := ChildCases.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have leader : call.task.process.leaderTid = t := by rw [facts.leaders t call.task found]; rfl
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  obtain ⟨last, body, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events
    (body := fun raw => growingStacks (Execve.execute raw)) rfl ran
  rw [events]
  refine EvSafe.growingAt (fun g => Quiet s.external g)
    (fun g id start count perm kind held => held.trans (Quiet.grow g id start count perm kind))
    ?_ (.refl _) body NoExits.nil
  intro ctx v last quiet run old
  have lookup (x : Tid) : ctx.kernel.task? x = s.external.task? x := by
    simp only [KernelData.task?,quiet.tasks]
  refine execute ((Handled.of_quiet quiet).ready ready) (facts.waits.of_tasks quiet.tasks)
    (quiet.current.trans current)
    ((lookup t).trans found) phase child leader ?_ rfl run old
  intro other t' got same
  rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
  · exact mine
  · subst isInit
    obtain rfl := Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
    exact (apart same).elim

end ProvableZdr.Gate.Proof.KfSigkill
