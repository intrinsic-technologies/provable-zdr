import ProvableZdr.Gate.Proof.Sub.KfSigkill.ChildQueuesOwner
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ChildQueuesResume
import ProvableZdr.Gate.Proof.Sub.KfChild.CalmWalk
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ChildWriteFd

/-! # A pre-exec child's own queue and mask across its pipe writes

`WriteOwner` (the child's `write`, 1) and `ResumeWriteOwner` (its pipe write retry). A pre-exec
child does not block SIGPIPE (the third clause of `Extra.ChildQueues`), its `write` names the write
end of its status pipe (`childWriteFd` and the incarnation's `SetupRow`), and its retry is a pipe
write by construction. In `Pipe.writePass`:
* with a reader, the pass is a `SetterFrame` (`SetterFrame.PipeIO.write_pass`);
* without one, `Tkill.send` sends the caller SIGPIPE under default dispositions: it is dropped (the
  kernel is kept), or it would be queued only on a caller that blocks it
  (`CalmWalk.prepare_queued_blocked`), or it is fatal and the group exit only drops queue entries
  and keeps every mask (`QueueSub.startGroup`); `notifyAfterWrite` is a `SetterFrame`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Walk
open ProvableZdr.Gate.Proof

namespace ChildQueues

/-! ## Reads -/

/-- Copy of `FatalIOChild.pipeOf_reads` (its module reaches `PendingFork`). -/
theorem pipeOf_reads_q (id : PipeId) :
    Walk.Reads ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem getPipe_reads (file : OpenFileId) :
    Walk.Reads ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

/-- Copy of `FatalIOChild.grow_openFiles`. -/
theorem grow_openFiles_q (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow k id start count permissions kind).openFiles = k.openFiles := by
  unfold StackGrowth.grow
  split
  · rfl
  · rfl

theorem task_of_current {k : KernelData} {tid : Tid} {t : Task} (cur : k.current = some tid)
    (got : k.currentTask? = some t) : k.task? tid = some t := by
  simpa only [KernelData.currentTask?, cur, Option.bind_some] using got

/-! ## The SIGPIPE of a caller that does not block it -/

/-- The fatal exit of the caller's group only drops queue entries (`IoKeeps.fatal`'s walk). -/
theorem fatal_sub {c last : Context} {t : Task} {status : ExitStatus} {value}
    (ready : Files.DeliveryReady c.kernel)
    (ran : (Exit.fatal t.process status).run c = .ok (value, last)) : QueueSub c.kernel last.kernel := by
  by_cases init : t.process = .namespaceInit
  · rw [init] at ran
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have ok : t.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  cases group : c.kernel.process? t.process with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction
  | some proc =>
    obtain ⟨p1, hit, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads hit (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact QueueSub.startGroup _ _ _ _ _

/-- `SIGPIPE` sent by the kernel to the selected caller, which does not block it, under default
dispositions: dropped (the kernel is kept) or fatal (the group exit only drops entries). -/
theorem sigpipe_sub {c last : Context} {owner : Tid} {receiver : Task} {out}
    (ready : Files.DeliveryReady c.kernel) (cur : c.kernel.current = some owner)
    (unblocked : Signal.member receiver.blockedSignals Signal.SIGPIPE = false)
    (ran : (Tkill.send owner receiver Signal.SIGPIPE Signal.SI_USER).run c = .ok (out, last)) :
    QueueSub c.kernel last.kernel := by
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) owner receiver Signal.SI_USER c mid delivery prep
  cases delivery with
  | dropped result =>
    cases tail
    first | (rw [eq]; exact .refl _) | (rw [← eq]; exact .refl _)
  | queued info =>
    have blocked := Sub.KfChild.CalmWalk.prepare_queued_blocked ready cur prep
    rw [unblocked] at blocked
    cases blocked
  | fatal =>
    unfold SendSignal.killCaller at tail
    obtain ⟨caller, next, read, body⟩ := run_bind_ok tail
    obtain ⟨rfl, _⟩ := run_getCurrentTask read
    have sub := fatal_sub (ready := by first | (rw [eq]; exact ready) | (rw [← eq]; exact ready)) body
    first | (rw [eq] at sub; exact sub) | (rw [← eq] at sub; exact sub)

set_option maxHeartbeats 1500000 in
/-- A pipe write pass of the selected owner, which does not block SIGPIPE, keeps its row's queue
and mask. -/
theorem writePass_owner {owner : Tid} (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count written : Nat) (first : Bool) {c last : Context} {out}
    (ready : Files.DeliveryReady c.kernel) (cur : c.kernel.current = some owner)
    (unblocked : ∀ t, c.kernel.task? owner = some t → Signal.member t.blockedSignals Signal.SIGPIPE = false)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first).run c = .ok (out, last)) :
    OwnerSub owner c.kernel last.kernel := by
  cases reader : c.kernel.pipeHasReader id with
  | true =>
    exact OwnerSub.of_sub (QueueSub.of_setter
      (SetterFrame.PipeIO.write_pass file opened id buffers count written first reader ran))
  | false =>
    revert ran
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
    intro ran
    obtain ⟨pipe, c1, got, ran1⟩ := run_bind_ok ran
    have same1 : c1.kernel = c.kernel := pipeOf_reads_q id got
    have ready1 : Files.DeliveryReady c1.kernel := by rw [same1]; exact ready
    have cur1 : c1.kernel.current = some owner := by rw [same1]; exact cur
    have unb1 : ∀ t, c1.kernel.task? owner = some t →
        Signal.member t.blockedSignals Signal.SIGPIPE = false := by
      rw [same1]; exact unblocked
    have qc : QueueSub c.kernel c1.kernel :=
      QueueSub.of_eqs (congrArg KernelData.tasks same1) (congrArg KernelData.processes same1)
    have t0 := Transfers.run_get_bind ran1
    dsimp only at t0
    have r1 : c1.kernel.pipeHasReader id = false := by rw [same1]; exact reader
    simp only [r1, Bool.not_false, ↓reduceIte] at t0
    obtain ⟨tid, c2, gc, t1⟩ := run_bind_ok (a := getCurrent) t0
    obtain ⟨rfl, cur2⟩ := run_getCurrent gc
    obtain ⟨recv, c3, gt, t2⟩ := run_bind_ok (a := getCurrentTask) t1
    obtain ⟨rfl, task⟩ := run_getCurrentTask gt
    obtain rfl : owner = tid := Option.some.inj (cur1.symm.trans cur2)
    obtain ⟨sent, c4, sendRan, t3⟩ := run_bind_ok (a := Tkill.send _ _ Signal.SIGPIPE Signal.SI_USER) t2
    have q4 := sigpipe_sub ready1 cur1 (unb1 recv (task_of_current cur1 task)) sendRan
    obtain ⟨_, c5, notified, t4⟩ := run_bind_ok
      (a := (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) t3
    have f5 := (privconst% ProvableZdr.Gate.Proof.ProcFrames
      ProvableZdr.Gate.Proof.SetterFrame.PipeIO.notify_after_write) id first notified
    have total := qc.trans (q4.trans (QueueSub.of_setter f5))
    have fin : last.kernel = c5.kernel := by
      first
        | (cases sent <;> exact congrArg Context.kernel (Prod.mk.inj (Except.ok.inj t4)).2.symm)
        | (revert t4; dsimp only; split <;> intro t4 <;>
            exact congrArg Context.kernel (Prod.mk.inj (Except.ok.inj t4)).2.symm)
    rw [fin]
    exact OwnerSub.of_sub total

/-- The pipe write retry of the selected owner, which does not block SIGPIPE. -/
theorem resumeWrite_owner {owner : Tid} (file : OpenFileId) (buffers : List UserBuffer)
    (count written : Nat) {c last : Context} {out}
    (ready : Files.DeliveryReady c.kernel) (cur : c.kernel.current = some owner)
    (unblocked : ∀ t, c.kernel.task? owner = some t → Signal.member t.blockedSignals Signal.SIGPIPE = false)
    (ran : (Pipe.resumeWrite file buffers count written).run c = .ok (out, last)) :
    OwnerSub owner c.kernel last.kernel := by
  unfold Pipe.resumeWrite at ran
  obtain ⟨⟨opened, id⟩, c1, got, tail⟩ := run_bind_ok ran
  have same1 : c1.kernel = c.kernel := getPipe_reads file got
  have ready1 : Files.DeliveryReady c1.kernel := by rw [same1]; exact ready
  have cur1 : c1.kernel.current = some owner := by rw [same1]; exact cur
  have unb1 : ∀ t, c1.kernel.task? owner = some t →
      Signal.member t.blockedSignals Signal.SIGPIPE = false := by
    rw [same1]; exact unblocked
  have qc : QueueSub c.kernel c1.kernel :=
    QueueSub.of_eqs (congrArg KernelData.tasks same1) (congrArg KernelData.processes same1)
  exact (OwnerSub.of_sub qc).trans (writePass_owner file opened id buffers count written false ready1 cur1 unb1 tail)

/-! ## The retry (`ResumeWriteOwner`) -/

/-- `ResumeWriteOwner`: the resumed task is selected, ready for default delivery, and keeps its
source mask, which does not block SIGPIPE. -/
theorem resumeWriteOwner : ResumeWriteOwner := by
  intro h s w k tid t e file buffers count written c mid out inv src old pre quiet ready row start ran
  have foundS : s.external.task? tid = some t := by
    simpa only [KernelData.task?, quiet.tasks] using row
  obtain ⟨t0, f0, a0⟩ := pre.2.2
  obtain rfl := Option.some.inj (foundS.symm.trans f0)
  have unb : Signal.member t.blockedSignals Signal.SIGPIPE = false := (old tid t pre.1 pre.2.1 foundS a0).2.2
  have readyC : Files.DeliveryReady c.kernel := start ▸
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
  have curC : c.kernel.current = some tid := by rw [start]; rfl
  have unbC : ∀ x, c.kernel.task? tid = some x → Signal.member x.blockedSignals Signal.SIGPIPE = false := by
    intro x fx
    rw [start] at fx
    unfold Resume.started at fx
    rw [LinuxUserProofs.task?_setTask, if_pos rfl] at fx
    cases fx
    exact unb
  exact resumeWrite_owner file buffers count written readyC curC unbC ran

/-! ## The `write` call (`WriteOwner`) -/

/-- A body whose runs keep the owner's row, through the catalog dispatch and the driver sweep. -/
theorem own_dispatch {owner : Tid} {k : KernelData} {nr : BitVec 64} {raw answers cpu result}
    {handler : Handler} (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      OwnerSub owner k last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : OwnerSub owner k result.kernel :=
  (Walk.dispatch_rel (R := OwnerSub owner k) (post := fun _ => True) which (fun ran => ⟨body ran, trivial⟩)
    (fun old quiet => old.trans (OwnerSub.of_sub (QueueSub.of_eqs quiet.tasks quiet.processes))) done).1

/-- The walk state of the child's `write`: a quiet step from its start, with the tables its
descriptor is read from (`FatalIOChild.ConditionalInputs`' shape). -/
abbrev OwnInputs (origin k : KernelData) : Prop :=
  Quiet origin k ∧ k.currentFileTable? = origin.currentFileTable? ∧ k.openFiles = origin.openFiles

theorem OwnInputs.grow {origin k : KernelData} (h : OwnInputs origin k) (id addr count perm kind) :
    OwnInputs origin (StackGrowth.grow k id addr count perm kind) := by
  have q := Quiet.grow k id addr count perm kind
  refine ⟨h.1.trans q, ?_, (grow_openFiles_q k id addr count perm kind).trans h.2.2⟩
  rw [← h.2.1]
  have tasks : (StackGrowth.grow k id addr count perm kind).task? = k.task? := by
    funext t; simp only [KernelData.task?, q.tasks]
  simp only [KernelData.currentFileTable?, KernelData.currentTask?, KernelData.fileTable?,
    q.current, tasks, q.tables]

theorem OwnInputs.sub {owner : Tid} {origin k : KernelData} (h : OwnInputs origin k) :
    OwnerSub owner origin k :=
  OwnerSub.of_sub (QueueSub.of_eqs h.1.tasks h.1.processes)

section WriteBody
open LinuxUser.Syscalls.Files Transfers

/-- `Write.execute` of the selected owner to a pipe (`FatalIOChild.writeBody`'s walk, without the
reader). -/
theorem writeBody_owner {owner : Tid} {origin : KernelData} (args : Write.Arguments)
    (selected : origin.current = some owner) (ready : Files.DeliveryReady origin)
    (unblocked : ∀ t, origin.task? owner = some t → Signal.member t.blockedSignals Signal.SIGPIPE = false)
    (pipe : ∀ table e file, origin.currentFileTable? = some table →
      table.descriptors.get? args.descriptor.toNat = some e →
      origin.openFiles.openFiles.get? e.openFileId = some file → ∃ id, file.target = .pipe id)
    {ctx last : Context} {out} (h : OwnInputs origin ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out, last)) : OwnerSub owner origin last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRan, tail⟩ := run_bind_ok tail
  obtain ⟨rfl, found⟩ := run_getFileTable tableRan
  obtain ⟨space, c2, spaceRan, tail⟩ := run_bind_ok tail
  obtain ⟨d, c3, dRan, tail⟩ := run_bind_ok tail
  have same : c3.kernel = c1.kernel := (Walk.Reads.descriptor _ _ _ dRan).trans (Walk.Reads.space spaceRan)
  have prior : OwnInputs origin c3.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.sub
  | some d =>
    dsimp only at tail
    have fd := descriptorContext_some dRan
    obtain ⟨id, pipeAt⟩ := pipe table d.entry d.openFile (h.2.1 ▸ found)
      (fd ▸ d.descriptorPresent) (h.2.2 ▸ d.openFilePresent)
    obtain ⟨checked, c4, check, r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have p : OwnInputs origin c4.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.sub
    · unfold FileOperations.write at r
      split at r <;> rename_i target <;> rw [pipeAt] at target <;> try (cases target; done)
      cases target
      unfold Pipe.write at r
      simp only [pure_bind] at r
      split at r
      · cases r; exact p.sub
      · refine p.sub.trans (writePass_owner _ _ _ _ _ _ _ ((Handled.of_quiet p.1).ready ready)
          (p.1.current.trans selected) (fun t ft => unblocked t ?_) r)
        simpa only [KernelData.task?, p.1.tasks] using ft

end WriteBody

/-- The selected owner's `write` (1) to a pipe keeps its row's queue and mask. -/
theorem write_owner {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k)
    (unblocked : ∀ t, k.task? owner = some t → Signal.member t.blockedSignals Signal.SIGPIPE = false)
    (pipe : ∀ table e file, k.currentFileTable? = some table →
      table.descriptors.get? (raw.arg1.setWidth 32).toNat = some e →
      k.openFiles.openFiles.get? e.openFileId = some file → ∃ id, file.target = .pipe id)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) : OwnerSub owner k r.kernel :=
  own_dispatch (handler := fun a => growingStacks
      (LinuxUser.Syscalls.Files.Write.execute (.decode a))) rfl
    (fun accepted => Contracts.Sink.growing_stacks_preserves _ (OwnInputs k) (OwnerSub owner k)
      (fun _ _ _ => writeBody_owner _ selected ready unblocked pipe) (fun _ a b c d e h => h.grow a b c d e)
      ⟨Quiet.refl _, rfl, rfl⟩ accepted) ran

/-- Copy of `FatalHandlers.descriptorFile_of_current` (its module reaches `CredentialPacket`). -/
theorem descriptorFile_of_current_q {s : KernelState} {tid : Tid} {task : Task} {fd : Nat}
    {table : FileTable} {e : DescriptorEntry} {file : OpenFile}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (tab : s.external.currentFileTable? = some table) (de : table.descriptors.get? fd = some e)
    (of : s.external.openFiles.openFiles.get? e.openFileId = some file) :
    descriptorFile? s tid fd = some file := by
  have t : s.external.fileTable? task.fileTable = some table := by
    simpa [KernelData.currentFileTable?, KernelData.currentTask?, current, found] using tab
  have de' : table.descriptors[fd]? = some e := by simpa only [Std.TreeMap.get?_eq_getElem?] using de
  have of' : s.external.openFiles.openFiles[e.openFileId]? = some file := by
    simpa only [Std.TreeMap.get?_eq_getElem?] using of
  simp [descriptorFile?, found, t, de', of']

/-- A pre-exec child's pending `write` names the write end of its status pipe (the first half of
`FatalWriter.childWriteReader_of_live`, without the reader). -/
theorem write_pipe {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 1)
    (file : OpenFile)
    (opened : descriptorFile? s tid ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat =
      some file) :
    ∃ id, file.target = .pipe id := by
  have domain := inv.endpoint.refined.lifetime.domain
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pre, f, tail, p, ph, split, birth, _, walk⟩ :=
    Extra.ChildTrack.incarnation src.extra.childTrack domain other found
  have resumable : Extra.taskResume? s tid =
      some ⟨true, call.entry.returnPoint.rip.toNat, call.entry.context⟩ := by
    simp [Extra.taskResume?, found, phase]
  obtain ⟨j, row⟩ := setupRow_of_resumable walk gate resumable
  have status := (row _ resumable).2.2.2.2.2.1
  rw [childWriteFd inv src other gate split birth walk call nr, status] at opened
  cases opened
  exact ⟨p.status, rfl⟩

/-- `WriteOwner`: the pre-exec caller is selected, ready for default delivery, does not block
SIGPIPE, and writes to a pipe. -/
theorem writeOwner : WriteOwner := by
  intro h s w answers t r inv src old current call pre nr ran
  have mi := src.machine
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨t0, f0, a0⟩ := pre.2.2
  have unblocked : ∀ x, s.external.task? t = some x →
      Signal.member x.blockedSignals Signal.SIGPIPE = false := by
    intro x fx
    obtain rfl := Option.some.inj (f0.symm.trans fx)
    exact (old t t0 pre.1 pre.2.1 f0 a0).2.2
  have pipe : ∀ table e file, s.external.currentFileTable? = some table →
      table.descriptors.get? ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some e →
      s.external.openFiles.openFiles.get? e.openFileId = some file → ∃ id, file.target = .pipe id :=
    fun table e file tab de of => write_pipe inv src pre.1 pre.2.1 call nr file
      (descriptorFile_of_current_q current found tab de of)
  exact (write_owner current ready unblocked pipe ran).keeps

end ChildQueues

end ProvableZdr.Gate.Proof.KfSigkill
