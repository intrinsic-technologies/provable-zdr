import ProvableZdr.Gate.Proof.Files.SocketClose
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadCarried

/-! # Boot ledger: the reply to PID 1's pending heartbeat `close`

`close_reply`: when the heartbeat socket is connected and nothing else holds its open file once
the descriptor is erased, the close returns 0, emits exactly the socket's `vsockClose` and keeps
every task, the NSM log and PID 1's other state. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem close_found {ctx after : Context} (args : Close.Arguments) {value} {table : FileTable}
    {entry : DescriptorEntry} {file : OpenFile} {task : Task}
    (ht : ctx.kernel.currentFileTable? = some table) (fd : table.descriptors.get? args.descriptor.toNat = some entry)
    (hf : ctx.kernel.openFiles.openFiles.get? entry.openFileId = some file)
    (taskAt : ctx.kernel.currentTask? = some task)
    (done_ : (Close.execute args).run ctx = .ok (value,after)) :
    ∃ es, (ctx.kernel.modifyFileTable task.fileTable (·.erase args.descriptor.toNat)).releaseOpenFileCheckedE
        entry.openFileId = .ok (after.kernel, es) ∧ after.events = ctx.events ++ es ∧ value = 0 := by
  simp only [Close.execute_eq, Close.executeE, getFileTable, StateT.run_bind, StateT.run_get, pure_bind, ht, StateT.run_pure] at done_
  let d : DescriptorContext ctx.kernel table := ⟨_,entry,file,fd,hf⟩
  simp only [VM.descriptorContext_run _ _ _ _ _ _ fd hf, pure_bind, getCurrentTask,
    StateT.run_bind, StateT.run_get] at done_
  simp only [taskAt, StateT.run_pure, pure_bind] at done_
  split at done_
  · cases done_
  · rw [StateT.run_bind] at done_
    cases read : Close.Choice.read.run ctx with
    | error stop => rw [read] at done_; cases done_
    | ok pair =>
      obtain ⟨choice,mid⟩ := pair
      cases choice
      rw [read] at done_
      cases release : Close.effectE ctx.kernel task d .complete with
      | error stop =>
        simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, StateT.bind,
          StateT.run, Except.bind, d, release] at done_
      | ok result =>
        obtain ⟨effect,notes⟩ := result
        obtain ⟨next,rfl,released⟩ := (privconst% ProvableZdr.Gate.Proof.Files.SocketClose
          ProvableZdr.Gate.Proof.Files.close_effect_release) release
        simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, StateT.bind,
          StateT.run, Except.bind, d] at release done_
        simp [release, applyEffect, setKernel, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, bind, StateT.bind, pure, StateT.pure, Except.pure,
          Except.bind] at done_
        obtain ⟨hv, rfl⟩ := done_
        have ev : mid.events = ctx.events := by
          unfold Close.Choice.read at read
          obtain ⟨a, m1, ra, tail⟩ := ProvableZdr.Gate.Contracts.Attempt.run_bind_ok read
          cases ctx with
          | mk k answers es failed cpu =>
            cases answers <;> cases ra
            dsimp only at tail
            split at tail <;> cases tail
            rfl
        exact ⟨notes, released, by simp [ev], hv.symm⟩

private theorem returning_body {k nr args answers cpu r body}
    (route : catalog.lookup nr = some (Handler.returning body))
    (raw : Syscalls.execute k nr args answers cpu = .ok r) :
    ∃ value last, (body args).run ⟨k, answers, [], none, cpu⟩ = .ok (value,last) ∧
      r.outcome = .returns value ∧ r.events = last.events ∧ (VM.NoKvm last.kernel → r.kernel = last.kernel) := by
  obtain ⟨last, ran, events, _, same⟩ := ProvableZdr.Gate.Proof.Cleanup.OpenEvents.dispatch_outcome_release route raw
  unfold Handler.returning at ran
  rw [StateT.run_map] at ran
  cases h : (body args).run ⟨k,answers,[],none,cpu⟩ with
  | error err => rw [h] at ran; contradiction
  | ok choice =>
    obtain ⟨v,ctx⟩ := choice
    rw [h] at ran
    obtain ⟨out, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    exact ⟨v, _, rfl, out.symm, events, same⟩

theorem released_nsm {k : KernelData} (h : VM.NoKvm k) (id : OpenFileId) :
    (VM.releasedFileResources k id).drivers.nsmRequests = k.drivers.nsmRequests := by
  simp only [VM.releasedFileResources, VM.releaseDriver_noKvm h id]
  repeat' split
  all_goals rfl

/-- Erasing one socket from the table releases exactly that socket's output. -/
private theorem outputs_erase {before after : KernelData} {id : SocketId} {sock : Socket}
    (erased : after.sockets.sockets = before.sockets.sockets.erase id)
    (found : before.socket? id = some sock) :
    KernelData.releaseOutputs before after =
      ((KernelData.releaseOutput? sock).map (Event.socketOutput id)).toList := by
  have hit : before.sockets.sockets[id]? = some sock := by
    simpa only [KernelData.socket?, SocketTable.socket?, Std.TreeMap.get?_eq_getElem?] using found
  have distinct : before.sockets.sockets.toList.Pairwise (fun a b => a.1 ≠ b.1) :=
    (Std.TreeMap.distinct_keys_toList (t := before.sockets.sockets)).imp
      fun h e => h (by rw [e]; exact Nat.compare_eq_eq.2 rfl)
  have mem : (id, sock) ∈ before.sockets.sockets.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit
  obtain ⟨l1, l2, split⟩ := List.append_of_mem mem
  have kept (p : SocketId × Socket) (m : p ∈ before.sockets.sockets.toList) (ne : p.1 ≠ id) :
      (before.sockets.sockets.erase id).contains p.1 = true := by
    obtain ⟨j, s⟩ := p
    have h := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp m
    rw [Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.getElem?_erase]
    have ne' : ¬ compare id j = .eq := fun eq => ne (Nat.compare_eq_eq.1 eq).symm
    simp [ne', h]
  have self : (before.sockets.sockets.erase id).contains id = false := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.getElem?_erase_self]
  rw [split] at distinct
  have cross := (List.pairwise_append.mp distinct).2.2
  have tail := (List.pairwise_cons.mp (List.pairwise_append.mp distinct).2.1).1
  have none1 : ∀ p ∈ l1, (before.sockets.sockets.erase id).contains p.1 = true := fun p hp =>
    kept p (by rw [split]; simp [hp]) (cross p hp (id, sock) (by simp))
  have none2 : ∀ p ∈ l2, (before.sockets.sockets.erase id).contains p.1 = true := fun p hp =>
    kept p (by rw [split]; simp [hp]) (Ne.symm (tail p hp))
  unfold KernelData.releaseOutputs
  rw [erased]
  let F : SocketId × Socket → Option Event := fun p =>
    if (before.sockets.sockets.erase id).contains p.1 = true then none
    else (KernelData.releaseOutput? p.2).map (Event.socketOutput p.1)
  show List.filterMap F before.sockets.sockets.toList = _
  -- The `if` is rewritten directly: `simp` would first unfold `contains` of the erased map.
  have e1 : List.filterMap F l1 = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      first
        | (dsimp only [F]; rw [if_pos (none1 p hp)])
        | (simp only [F, none1 p hp, if_true])
        | (show (if _ then none else _) = none; rw [if_pos (none1 p hp)])
  have e2 : List.filterMap F l2 = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      first
        | (dsimp only [F]; rw [if_pos (none2 p hp)])
        | (simp only [F, none2 p hp, if_true])
        | (show (if _ then none else _) = none; rw [if_pos (none2 p hp)])
  have e0 : F (id, sock) = (KernelData.releaseOutput? sock).map (Event.socketOutput id) := by
    simp [F, self]
  rw [split, List.filterMap_append, List.filterMap_cons, e1, e2, e0]
  cases KernelData.releaseOutput? sock <;> rfl

/-- Nothing but the erased descriptor holds the descriptor's open file. -/
def SoleHolder (s : KernelState) (fd : Nat) : Prop :=
  ∀ t table desc, s.external.task? pid1 = some t → s.external.fileTable? t.fileTable = some table →
    table.descriptors.get? fd = some desc →
    (s.external.modifyFileTable t.fileTable (·.erase fd)).openFileHeld desc.openFileId = false

/-- The facts of the reply to PID 1's heartbeat close. -/
structure CloseReplied (s u : KernelState) (es : List Event) (entry : SyscallEntry) (task : Task) (id : Nat) :
    Prop where
  events : es = [.socketOutput id .vsockClose]
  found : u.external.task? pid1 = some {task with phase := .user}
  current : u.external.current = some pid1
  context : Machine.ThreadContext.capture u = entry.complete 0
  others : ∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t
  nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests

theorem close_reply {s u es answers} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 3) {fd id : Nat} {f : OpenFile}
    (fdArg : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = fd)
    (hf : descriptorFile? s pid1 fd = some f) (tgt : f.target = .socket id)
    (live : HeartbeatLive s fd) (sole : SoleHolder s fd)
    (step : Engine.step P s (.reply answers) = .next u es) :
    CloseReplied s u es call.entry call.task id := by
  obtain ⟨_, row, phase⟩ := pendingSyscall_lookup call
  obtain ⟨r, ran, done⟩ := K2c.reply_run mi call cur pend step
  rw [nr] at ran
  have route : catalog.lookup 3 = some (Handler.returning fun raw => Close.execute (.decode raw)) := rfl
  obtain ⟨value, last, body, out, events, kernel⟩ := returning_body route ran
  obtain ⟨table, desc, htab, hdesc, hopen⟩ := descriptorFile_parts row hf
  have tab : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?, KernelData.currentTask?, cur, row, htab]
  have taskAt : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?, cur, row]
  obtain ⟨es', released, evs, rfl⟩ := close_found (Close.Arguments.decode (Engine.syscallArguments call.entry.context))
    (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) tab (by rw [← fdArg] at hdesc; exact hdesc)
    hopen taskAt body
  change (Close.Arguments.decode (Engine.syscallArguments call.entry.context)).descriptor.toNat = fd at fdArg
  rw [fdArg] at released
  let closed := s.external.modifyFileTable call.task.fileTable (·.erase fd)
  have noKvmC : VM.NoKvm closed := ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩
  have unheld : closed.openFileHeld desc.openFileId = false := sole call.task table desc row htab hdesc
  obtain ⟨sock, p, q, hso, conn⟩ := live f hf
  rw [tgt] at hso
  change closed.releaseOpenFileCheckedE desc.openFileId = _ at released
  obtain ⟨-, lkE, lesE⟩ := KernelData.releaseOpenFileCheckedE_ok released
  let mid := VM.releasedFileResources closed desc.openFileId
  have atMid : closed.releaseOpenFile desc.openFileId =
      {mid with sockets.sockets := mid.sockets.sockets.erase id} := by
    rw [KernelData.releaseOpenFile_eq, if_neg (by simp [unheld])]
    simp only [show closed.openFiles.openFiles.get? desc.openFileId = some f from hopen, Option.map_some,
      tgt, OpenTarget.testSocket]
    all_goals rfl
  have lk : {mid with sockets.sockets := mid.sockets.sockets.erase id} = last.kernel :=
    (lkE.trans atMid).symm
  have les : [Event.socketOutput id .vsockClose] = es' := by
    rw [lesE, ← lk, outputs_erase (before := closed)
      (after := {mid with sockets.sockets := mid.sockets.sockets.erase id})
      (show mid.sockets.sockets.erase id = closed.sockets.sockets.erase id by
        rw [show mid.sockets = closed.sockets from
          KernelData.releasedFileResources_sockets closed desc.openFileId])
      (show closed.socket? id = some sock from hso)]
    simp [KernelData.releaseOutput?, conn]
  have keptR := VM.releasedFileResources_kept noKvmC desc.openFileId
  have noKvmL : VM.NoKvm last.kernel := by rw [← lk]; exact ⟨keptR.noKvm.files, keptR.noKvm.vms⟩
  have rk := kernel noKvmL
  have tasks : r.kernel.tasks = s.external.tasks := by rw [rk, ← lk]; exact keptR.tasks
  have curR : r.kernel.current = s.external.current := by rw [rk, ← lk]; exact keptR.current
  have nsmR : r.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests := by
    rw [rk, ← lk]; exact released_nsm noKvmC desc.openFileId
  have rowR : r.kernel.task? pid1 = some call.task := by simpa only [KernelData.task?, tasks] using row
  obtain ⟨parent, saved, rfl, evOut⟩ := K2c.quiet_return out
    (fun t got => mi.pid1.pid1Quiet.not_pending (by simpa only [KernelData.task?, tasks] using got))
    (fun t got => (mi.pid1.settled t (by simpa only [KernelData.task?, tasks] using got)).notify)
    done
  obtain ⟨_, prow, pphase⟩ := pendingSyscall_lookup parent
  have ptask : parent.task = call.task := Option.some.inj (prow.symm.trans rowR)
  have pentry : parent.entry = call.entry := by
    have e : Task.Phase.syscall parent.entry = .syscall call.entry :=
      pphase.symm.trans ((congrArg Task.phase ptask).trans phase)
    injection e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evOut, events, evs, ← les]; rfl
  · simp [Engine.resumeSyscall, task?_setTask, ptask]
  · show r.kernel.current = _
    rw [curR]; exact cur
  · rw [pentry]; exact K2c.capture_installUser (call.entry.complete 0) {s with external := r.kernel}
  · intro t ne
    change (r.kernel.setTask pid1 _).task? t = _
    rw [task?_setTask, if_neg (Ne.symm ne)]
    simp only [KernelData.task?, tasks]
  · exact nsmR

end ProvableZdr.Gate.Proof.Boot.K2d
