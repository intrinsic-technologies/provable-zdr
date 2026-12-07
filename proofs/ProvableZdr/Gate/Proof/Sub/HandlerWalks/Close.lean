import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Quiet
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Contracts.Cleanup.Close
import ProvableZdr.Gate.Contracts.Launch.CloseReply
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

private theorem returning_body {k nr args answers cpu r body}
    (route : catalog.lookup nr = some (Handler.returning body))
    (raw : Syscalls.execute k nr args answers cpu = .ok r) :
    ∃ value last, (body args).run ⟨k, answers, [], none, cpu⟩ = .ok (value,last) ∧
      r.outcome = .returns value ∧ r.events = last.events ∧ (VM.NoKvm last.kernel → r.kernel = last.kernel) := by
  obtain ⟨last, ran, events, _, same⟩ := Cleanup.OpenEvents.dispatch_outcome_release route raw
  unfold Handler.returning at ran
  rw [StateT.run_map] at ran
  cases h : (body args).run ⟨k,answers,[],none,cpu⟩ with
  | error err => rw [h] at ran; contradiction
  | ok choice =>
    obtain ⟨v,ctx⟩ := choice
    rw [h] at ran
    obtain ⟨out, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    exact ⟨v, _, rfl, out.symm, events, same⟩

/-- If the checked close of a pipe reaches the catalog's accepted result, the release
satisfied the epoll scan condition. Even a final description can take this path. -/
private theorem pipe_ready {k : KernelData} {id f pipe}
    (atFile : k.openFiles.openFiles.get? id = some f) (target : f.target = .pipe pipe)
    (gap : k.watchedReleaseGap? id = none) : VM.QuietCloseFile k id := by
  have held : k.openFileHeld id = k.openFileHeldByDescriptorOrWait id := by
    simp only [Std.TreeMap.get?_eq_getElem?] at atFile
    simp [KernelData.openFileHeld, KernelData.openFileHeldByDriver, KernelData.openFileHeldByKvm,
      KernelData.openFileHeldByVcpuMapping, KernelData.openFileHeldByKvmRun, atFile, target,
      OpenTarget.testKvmObject]
  refine ⟨?_, ?_⟩
  · intro opened found _ _ path
    cases Option.some.inj (atFile.symm.trans found)
    cases holding : k.openFileHeld id with
    | true => exact Or.inl (held.symm.trans holding)
    | false =>
      right
      cases watched : k.openFileWatchedByScanningEpoll id with
      | false => rfl
      | true =>
        rw [Std.TreeMap.get?_eq_getElem?] at atFile
        simp [KernelData.watchedReleaseGap?, KernelData.pipeReleaseGap?, OpenTarget.testPipe, holding, atFile, path, watched, target] at gap
  · intro opened found sid socket
    cases Option.some.inj (atFile.symm.trans found)
    rw [target] at socket
    contradiction

/-- Invert an accepted close even when its descriptor is missing or dangling. A present pipe
either remains held or is released with no socket event, and a failed lookup returns EBADF. -/
theorem close_dispatch {k : KernelData} {args answers cpu r} {task : Task}
    (cur : k.currentTask? = some task) (safe : VM.NoKvm k)
    (pipe : ∀ table entry f, k.currentFileTable? = some table →
      table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
      k.openFiles.openFiles.get? entry.openFileId = some f → ∃ id, f.target = .pipe id)
    (raw : Syscalls.execute k 3 args answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ r.events = [] ∧ VM.CloseOutcome k args v r.kernel := by
  have route : catalog.lookup 3 = some (Handler.returning fun raw => Close.execute (.decode raw)) := rfl
  obtain ⟨v,last,ran,out,events,done_⟩ := returning_body route raw
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  let fd := (args.arg1.setWidth 32).toNat
  change (Close.execute (Close.Arguments.decode args)).run ctx = .ok (v,last) at ran
  rw [Close.execute_eq] at ran
  unfold Close.executeE Close.Arguments.decode at ran
  have one := Transfers.run_get_bind ran
  obtain ⟨table, c1, getTable, cont⟩ := run_bind_ok one
  obtain ⟨rfl, files⟩ := Transfers.run_getFileTable getTable
  obtain ⟨d, c2, desc, tail⟩ := run_bind_ok cont
  have missing (lookup : (descriptorContext? k table fd).run ctx = pure (none,ctx))
      (absent : ∀ entry, table.descriptors.get? fd = some entry → k.openFiles.openFiles.get? entry.openFileId = none) :
      ∃ n, r.outcome = .returns n ∧ r.events = [] ∧ VM.CloseOutcome k args n r.kernel := by
    change (descriptorContext? k table fd).run ctx = .ok (d,c2) at desc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (lookup.symm.trans desc))
    have eq : (Errno.EBADF.result,ctx) = (v,last) := Except.ok.inj tail
    obtain ⟨val, state⟩ := Prod.mk.inj eq
    have same : r.kernel = k := (done_ (state ▸ safe)).trans (congrArg Context.kernel state.symm)
    exact ⟨_, out.trans (congrArg Syscalls.Outcome.returns val.symm), events.trans (congrArg Context.events state.symm),
      same.symm ▸ VM.CloseOutcome.badf files absent⟩
  cases descriptor : table.descriptors.get? fd with
  | none =>
    exact missing (VM.descriptorContext_run_none k table fd ctx descriptor)
      (fun _ slot => by rw [descriptor] at slot; cases slot)
  | some entry =>
    cases opened : k.openFiles.openFiles.get? entry.openFileId with
    | none =>
      exact missing (VM.descriptorContext_run_dangling k table fd entry ctx descriptor opened)
        (fun _ slot => Option.some.inj (descriptor.symm.trans slot) ▸ opened)
    | some file =>
      obtain ⟨pid, atPipe⟩ := pipe table entry file files descriptor opened
      have lookup := VM.descriptorContext_run k table fd entry file ctx descriptor opened
      change (descriptorContext? k table fd).run ctx = .ok (d,c2) at desc
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (lookup.symm.trans desc))
      obtain ⟨caller,c3,callerRun,body⟩ := run_bind_ok tail
      obtain ⟨rfl,which⟩ := run_getCurrentTask callerRun
      cases Option.some.inj (cur.symm.trans which)
      dsimp only at body
      split at body
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok body
        cases bad
      · rename_i gap
        let closed := k.modifyFileTable task.fileTable (·.erase fd)
        have noGap : closed.watchedReleaseGap? entry.openFileId = none := by
          cases g : closed.watchedReleaseGap? entry.openFileId with
          | none => rfl
          | some reason => exact (gap reason g).elim
        have q : VM.QuietCloseFile closed entry.openFileId := pipe_ready (k := closed) opened atPipe noGap
        have ready : VM.CloseReady k args := ⟨⟨task, table, cur, files, fun row slot => by
          cases Option.some.inj (descriptor.symm.trans slot)
          exact ⟨by rw [opened]; rfl, q⟩⟩, safe⟩
        rcases VM.close_every_of_ready (cpu := cpu) k args answers ready with ⟨err, stop⟩ | ⟨value,k',how,run⟩
        · change Syscalls.execute k 3 args answers cpu = _ at stop
          rw [raw] at stop
          contradiction
        · cases Except.ok.inj (raw.symm.trans run)
          exact ⟨value, rfl, rfl, how⟩

theorem close_result_log {k u : KernelData} {args v} (safe : VM.NoKvm k)
    (how : VM.CloseOutcome k args v u) : u.drivers.nsmRequests = k.drivers.nsmRequests := by
  cases how with
  | badf => rfl
  | closed => exact (privconst% ProvableZdr.Gate.Contracts.Cleanup.Close
      ProvableZdr.Gate.Proof.Cleanup.close_log) safe _ _ _

/-- A close reply returns through the original parent entry. The raw handler either removes
the pipe end or returns EBADF, and completion installs the corresponding user context. -/
theorem close_reply_frame {h s w u es c answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3)
    (pipe : ∀ f, (Edge.mk s (.reply answers) u es).callFile c = some f → ∃ id, f.target = .pipe id) :
    ∃ (p : KernelData.PendingSyscall s.external pid1) (v : BitVec 64) (k : KernelData),
      s.external.pendingSyscall? pid1 = some p ∧ VM.CloseOutcome s.external c.args v k ∧
      c.result = some v.toInt ∧ es = [] ∧ Control.selected u ∧
      u.external = k.setTask pid1 {p.task with phase := .user} ∧
      Machine.ThreadContext.capture u = p.entry.complete v := by
  obtain ⟨ref, pending, number, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  revert ref pending number args
  rw [who]
  intro p pending number args
  have present : s.external.task? pid1 = some p.task := (Contracts.Attempt.ref_task p).1
  have selected : s.external.current = some pid1 := p.selected
  have current : s.external.currentTask? = some p.task := by simp [KernelData.currentTask?, selected, present]
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr] at ran
  obtain ⟨v, out, events, how⟩ := close_dispatch current inv.endpoint.noKvm (args := c.args)
    (by
      intro table entry f tbl slot opened
      apply pipe f
      have row : s.external.fileTable? p.task.fileTable = some table := by
        simpa [KernelData.currentFileTable?, current] using tbl
      simp only [Edge.callFile, who, descriptorFile?, Option.bind_eq_bind, present, row, slot, opened, Option.bind_some]) ran
  have tasks := (how.kept inv.endpoint.noKvm).2.1
  have same : r.kernel.task? pid1 = s.external.task? pid1 := by simp only [KernelData.task?, tasks]
  have quiet (t) (row : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseqNotify = false :=
    ⟨inv.endpoint.pid1Quiet.not_pending (same ▸ row), (mi.pid1.settled t (same ▸ row)).notify⟩
  obtain ⟨caller, resumed⟩ := Contracts.Attempt.complete_returns out quiet done_
  obtain ⟨_,callerAt,phase⟩ := pendingSyscall_lookup caller
  have sameTask : caller.task = p.task := Option.some.inj ((same ▸ callerAt).symm.trans present)
  have sameEntry : caller.entry = p.entry := Task.Phase.syscall.inj
    (phase.symm.trans (sameTask ▸ (Contracts.Attempt.ref_task p).2.1))
  have post : u.external = r.kernel.setTask pid1 {p.task with phase := .user} := by rw [resumed, ← sameTask]; rfl
  obtain ⟨user,rax,afterEvents,_⟩ := Cleanup.completed_reply_value out (fun t row => (quiet t row).1) done_
  have value := Cleanup.observed_completed_result seen (who ▸ user) rax
  refine ⟨p,v,r.kernel,pending,how,value,afterEvents.trans events,?_,post,?_⟩
  · exact ⟨by rw [post]; exact caller.selected, by simp [post,task?_setTask,Task.Phase.isUser]⟩
  · rw [resumed]; exact congrArg (fun en : SyscallEntry => en.complete v) sameEntry

theorem quiet_close_reply (answers : List Answer) : QuietAt 3 (.reply answers) := by
  intro h s w u es c inv mi step seen who nr pipe
  obtain ⟨_,v,k,_,how,_,empty,_,post,_⟩ := close_reply_frame inv mi step seen who nr (pipe (by decide))
  exact ⟨by simp [empty], by rw [post]; change k.drivers.nsmRequests = _; exact close_result_log inv.endpoint.noKvm how⟩

/-- In the overflow cleanup the parent has no pipe descriptor. Its close of a would-be
pipe therefore returns EBADF, and the parent's installed context keeps every descriptor. -/
theorem noGatePipes_close_reply {h s w u es c answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3)
    (pipe : ∀ f, (Edge.mk s (.reply answers) u es).callFile c = some f → ∃ id, f.target = .pipe id)
    (empty : NoGatePipes s) : NoGatePipes u := by
  obtain ⟨p,v,k,_,how,_,_,_,post,_⟩ := close_reply_frame inv mi step seen who nr pipe
  have found : s.external.task? pid1 = some p.task := (Contracts.Attempt.ref_task p).1
  have current : s.external.current = some pid1 := p.selected
  have unheld (table entry f) (tab : s.external.currentFileTable? = some table)
      (slot : table.descriptors.get? (c.args.arg1.setWidth 32).toNat = some entry)
      (file : s.external.openFiles.openFiles.get? entry.openFileId = some f) : False := by
    have atFd : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f := by
      have t : s.external.fileTable? p.task.fileTable = some table := by
        simpa [KernelData.currentFileTable?,KernelData.currentTask?,current,found] using tab
      simp only [descriptorFile?, Option.bind_eq_bind, found, t, slot, file, Option.bind_some]
    obtain ⟨id,target⟩ := pipe _ (by simpa only [Edge.callFile,who] using atFd)
    exact empty _ _ atFd id target
  have rawKept {k' : KernelData} {val} (result : VM.CloseOutcome s.external c.args val k') : k' = s.external := by
    cases result with
    | badf => rfl
    | closed _ tab slot opened _ =>
      obtain ⟨f,atFile⟩ := Option.isSome_iff_exists.mp opened
      exact (unheld _ _ f tab slot atFile).elim
  rw [rawKept how] at post
  intro fd f hit
  apply empty fd f
  have parent : u.external.task? pid1 = some {p.task with phase := .user} := by
    simp [post,task?_setTask]
  simp only [descriptorFile?, parent, found, Option.bind_eq_bind, Option.bind_some] at hit ⊢
  simpa only [post, KernelData.setTask, KernelData.fileTable?] using hit

theorem quiet_fork_reply (answers : List Answer) : QuietAt 57 (.reply answers) := by
  intro h s w u es c inv mi step seen who nr _
  obtain ⟨events, log, _⟩ := fork_kernel_frame inv mi step seen who nr
  exact ⟨by simp [events], log⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
