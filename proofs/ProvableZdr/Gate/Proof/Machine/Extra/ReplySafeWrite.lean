import ProvableZdr.Gate.Proof.Machine.Extra.ChildWriteDescriptor
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseGroup
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeRead
import ProvableZdr.Gate.Proof.Files.WriteDescriptorResult
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteCopies
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWrite
import ProvableZdr.Gate.Contracts.Wire.SendRetryShutdown
import ProvableZdr.Gate.TraceProofs.PipeWritePass

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- The two remaining write paths are PID 1's transfer and the pre-exec
child's reporter. Both share the dispatch proof for an absent descriptor. -/
theorem writeCompleted_of_descriptors
    (parent : ∀ {h s w answers r}, Invariant installed h s w → SourceFacts h s →
      ∀ call : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context = 1 →
      ¬ MissingScalar s.external (Engine.syscallArguments call.entry.context) →
      execute s.external 1 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      replySafe.Direct pid1 r)
    (reporter : ∀ {h s w tid answers r}, Invariant installed h s w → SourceFacts h s →
      ∀ call : KernelData.PendingSyscall s.external tid, tid ≠ pid1 → childExecutable s tid ≠ some 4 →
      s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 1 →
      ¬ MissingScalar s.external (Engine.syscallArguments call.entry.context) →
      execute s.external 1 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      Quiet.SafeResult (Engine.completeSyscall P s tid r)) : Completed 1 := by
  intro h s w tid answers r inv src call pending turn nr ran ready nonrestore check
  by_cases absent : MissingScalar s.external (Engine.syscallArguments call.entry.context)
  · exact missingScalarSafe src call (.inr rfl) absent ran check
  by_cases init : tid = pid1
  · subst tid
    exact (check (parent inv src call pending nr absent ran)).elim
  · have gate : childExecutable s tid ≠ some 4 := by
      intro image
      unfold childExecutable at image
      simp [engineTurn, actor, call.selected, init, image] at turn
    exact reporter inv src call init gate pending nr absent ran

open Procs.Retry.Write Syscalls.Files

private abbrev NormalValue (v : BitVec 64) := Errno.restartCode? v = none
private def NormalOption : Option (BitVec 64) → Prop
  | none => True
  | some v => NormalValue v

private theorem producedBind {α β : Type} {a : SysM α} {k : α → SysM β} {p : α → Prop} {q : β → Prop}
    (before : Produces a p) (more : ∀ x, p x → Produces (k x) q) : Produces (a >>= k) q := by
  intro c last v run
  obtain ⟨x,mid,first,rest⟩ := Contracts.Attempt.run_bind_ok run
  exact more x (before first) rest

private theorem writeErrorNormal (e : WriteError) : NormalValue e.toErrno.result := by cases e <;> decide

private theorem writeEffectNormal {k : KernelData} {table} (ctx : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k ctx) : NormalValue (Write.effect k (.file ctx) choice).value := by
  cases choice with
  | failedBeforeTransfer failure =>
    simp only [Write.effect,Files.file_write_eq]
    exact writeErrorNormal failure
  | transferred success =>
    simp only [Write.effect,Files.file_write_eq]
    split
    · exact (by decide : NormalValue 0)
    · apply ordinaryByteCount
      have := success.count.bounded
      have h := success.regular.bound_eq
      dsimp only at h
      omega
  | stoppedDuringTransfer stopped =>
    simp only [Write.effect,Files.file_write_eq]
    split
    · exact writeErrorNormal _
    · apply ordinaryByteCount
      have := stopped.written.property
      have h := stopped.regular.bound_eq
      dsimp only at h
      omega

private theorem fileSizeValue : Produces failAtFileSizeLimit NormalValue := by
  unfold failAtFileSizeLimit
  exact produces_bind (fun _ => produces_ret (by decide))

private theorem normalNone : Produces (pure none) NormalOption := produces_ret True.intro

private theorem normalSome (v : BitVec 64) (ok : NormalValue v) : Produces (pure (some v)) NormalOption := by
  rintro _ _ _ ⟨⟩; exact ok

private theorem producedReturn (v : BitVec 64) (ok : NormalValue v) :
    Produces (pure (.returns v : Outcome)) (fun o => ∃ v, o = .returns v ∧ NormalValue v) := by
  rintro _ _ _ ⟨⟩; exact ⟨_,rfl,ok⟩

private theorem limitValue (md file lim pos n) : Produces (limitRefusal? md file lim pos n) NormalOption := by
  have atLimit : Produces (WriteError.readAtFileSizeLimit md) NormalValue := by
    unfold WriteError.readAtFileSizeLimit
    repeat' first
      | with_reducible exact fileSizeValue
      | with_reducible exact produces_ret (writeErrorNormal _)
      | with_reducible apply produces_throw
      | with_reducible refine produces_bind (fun _ => ?_)
      | dsimp only
      | split
  unfold limitRefusal?
  repeat' first
    | with_reducible exact normalNone
    | with_reducible exact normalSome _ (writeErrorNormal _)
    | with_reducible exact producedBind atLimit (fun v ok => normalSome v ok)
    | with_reducible refine produces_bind (fun _ => ?_)
    | dsimp only
    | split

private theorem refusedEffect (k : KernelData) (e : WriteError) :
    Produces (do return some (← applyEffect (.returning e.toErrno.result k))) NormalOption := by
  rintro _ _ _ ⟨⟩; exact writeErrorNormal e

private theorem refusalValue {k : KernelData} {ctx : WriteTransferContext} (known : WriteKnownContext k ctx) (md cred) :
    Produces (known.refusal? "write" md cred) NormalOption := by
  unfold WriteKnownContext.refusal? writeRefusal?
  refine producedBind (limitValue _ _ _ _ _) (fun ans normal => ?_)
  cases ans with
  | some v => exact normalSome _ normal
  | none =>
    dsimp only
    repeat' first
      | with_reducible exact normalNone
      | with_reducible exact refusedEffect _ _
      | with_reducible apply produces_throw
      | with_reducible refine produces_bind (fun _ => ?_)
      | dsimp only
      | split

/-- The write refuses an immutable file before the transfer (`immutableRefusal?`, lean-x86) with
`EPERM` or a replied write error. -/
private theorem immutableValue (call : String) (md : FileMetadata) : Produces (immutableRefusal? call md) NormalOption := by
  unfold immutableRefusal?
  repeat' first
    | with_reducible exact normalNone
    | with_reducible exact normalSome _ (by decide)
    | with_reducible exact normalSome _ (writeErrorNormal _)
    | with_reducible apply produces_throw
    | with_reducible refine produces_bind (fun _ => ?_)
    | dsimp only
    | split

theorem regularWriteValue {k : KernelData} {table} (d : DescriptorContext k table) (space buf count) :
    Produces (Write.executeFile d space buf count) (fun o => ∃ v, o = .returns v ∧ NormalValue v) := by
  have mapEffect {e : Syscalls.Effect} (normal : NormalValue e.value) :
      Produces (Outcome.returns <$> applyEffect e) (fun o => ∃ v, o = .returns v ∧ NormalValue v) := by
    rintro _ _ _ ⟨⟩
    exact ⟨_,rfl,normal⟩
  unfold Write.executeFile
  repeat' first
    | with_reducible exact mapEffect (writeEffectNormal _ _)
    | with_reducible exact producedReturn _ (by decide)
    | with_reducible exact producedReturn _ (by assumption)
    | (rename_i eq; cases eq; exact producedReturn _ (by assumption))
    | with_reducible apply produces_throw
    | with_reducible refine producedBind (refusalValue _ _ _) (fun opt good => ?_)
    | with_reducible refine producedBind (immutableValue _ _) (fun opt good => ?_)
    | with_reducible refine producedBind (limitValue _ _ _ _ _) (fun opt good => ?_)
    | with_reducible refine produces_bind (fun _ => ?_)
    | dsimp only
    | split

/-- The caller and its signal disposition through the nonblocking parts of a write.
Filesystem privilege changes and socket queue edits keep these fields. -/
private structure WriteRows (k u : KernelData) : Prop where
  current : u.current = k.current
  tasks : u.tasks = k.tasks
  groups : u.processes = k.processes
  host : u.hostFacts = k.hostFacts
  reaper : u.namespaceReaper = k.namespaceReaper

private theorem WriteRows.refl (k : KernelData) : WriteRows k k := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem WriteRows.trans {k m u} (first : WriteRows k m) (second : WriteRows m u) : WriteRows k u :=
  ⟨second.current.trans first.current,second.tasks.trans first.tasks,second.groups.trans first.groups,
    second.host.trans first.host,second.reaper.trans first.reaper⟩

private structure ParentWriter (k : KernelData) : Prop where
  current : k.current = some pid1
  process : Pid1ProcessFacts k
  quiet : Cleanup.Pid1SignalsQuiet k
  actions : Files.defaultActions k

private theorem ParentWriter.frame {k u} (src : ParentWriter k) (rows : WriteRows k u) : ParentWriter u := by
  have tasks (id) : u.task? id = k.task? id := by simp only [KernelData.task?,rows.tasks]
  have groups (id) : u.process? id = k.process? id := by simp only [KernelData.process?,rows.groups]
  refine ⟨rows.current.trans src.current,⟨?_,rows.reaper.trans src.process.reaper,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rw [rows.host]; exact src.process.rootNamespace
  · rw [tasks]; exact src.process.task
  · rw [groups]; exact src.process.group
  · intro t row; exact src.quiet.task t ((tasks _).symm.trans row)
  · intro p row; exact src.quiet.group p ((groups _).symm.trans row)
  · intro id p row; exact src.actions _ _ ((groups _).symm.trans row)

private theorem ParentWriter.sizeSignal {c : Context} (src : ParentWriter c.kernel) :
    SendSignal.sendFileSizeSignal.run c = .ok ((),c) := by
  obtain ⟨t,row,pid,idle,filters⟩ := src.process.task
  have found : c.kernel.currentTask? = some t := by simp [KernelData.currentTask?,src.current,row]
  have selected : getCurrent.run c = .ok (pid1,c) := by simp [getCurrent,StateT.run_bind,src.current]; rfl
  have task : getCurrentTask.run c = .ok (t,c) := by simp [getCurrentTask,StateT.run_bind,found]; rfl
  have mask := (src.quiet.task t row).2.2
  obtain ⟨p,group,_,_,_⟩ := src.process.group
  have proc : c.kernel.currentProcess? = some p := by simp [KernelData.currentProcess?,found,pid,group]
  have actionRun : (SendSignal.action p Signal.SIGXFSZ).run c = .ok (p.action Signal.SIGXFSZ,c) := rfl
  have discard : (SendSignal.discardInitStop t.process Signal.SIGXFSZ).run c = .ok (false,c) := rfl
  have unblocked : Signal.member t.blockedSignals Signal.SIGXFSZ = false := by rw [mask]; rfl
  have ignored : (SendSignal.ignored c.kernel t.process false (p.action Signal.SIGXFSZ) Signal.SIGXFSZ).run c = .ok (true,c) := by
    rw [pid]
    rcases src.actions _ _ group Signal.SIGXFSZ with df | ig <;>
      simp [SendSignal.ignored,src.process.unkillable,Signal.Action.ignores, *, Signal.SIG_DFL,Signal.SIG_IGN] <;> rfl
  have prepare : (SendSignal.prepare pid1 t Signal.SIGXFSZ Signal.SI_USER).run c = .ok (.dropped 0,c) := by
    unfold SendSignal.prepare
    simp only [StateT.run_bind,StateT.run_get,pure_bind,task,Contracts.Wire.ok_bind,
      show getProcess.run c = .ok (p,c) by simp [getProcess,StateT.run_bind,proc]; rfl,
      idle,Option.isSome_none,Bool.false_eq_true,ite_false,discard,actionRun,unblocked,ignored,ite_true]
    rfl
  unfold SendSignal.sendFileSizeSignal
  rw [StateT.run_bind,selected,Contracts.Wire.ok_bind,StateT.run_bind,task,Contracts.Wire.ok_bind]
  rw [StateT.run_bind,prepare,Contracts.Wire.ok_bind]
  rfl

private theorem fileRows {k : KernelData} {table} (ctx : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k ctx) :
    let u := (Write.effect k (.file ctx) choice).kernel
    u.current = k.current ∧ u.tasks = k.tasks := by
  have changeFile (pos n : Nat) (bytes : List UInt8) :
      let m := (k.writeFile ctx.file pos bytes).removeFilePrivileges ctx.file ctx.credentials
      let u := m.setOpenFileOffset ctx.entry.openFileId ctx.openFile n
      u.current = k.current ∧ u.tasks = k.tasks ∧ m.current = k.current ∧ m.tasks = k.tasks := by
    have quiet := Quiet.written k ctx.file pos bytes ctx.credentials
    exact ⟨quiet.current,quiet.tasks,quiet.current,quiet.tasks⟩
  cases choice with
  | failedBeforeTransfer fail =>
    simp only [Write.effect,Files.file_write_eq]
    split <;> exact ⟨rfl,rfl⟩
  | transferred success =>
    simp only [Write.effect,Files.file_write_eq]
    split
    · exact ⟨rfl,rfl⟩
    · exact ⟨(changeFile _ _ _).1,(changeFile _ _ _).2.1⟩
  | stoppedDuringTransfer stop =>
    simp only [Write.effect,Files.file_write_eq]
    split
    · exact (changeFile _ 0 _).2.2
    · exact ⟨(changeFile _ _ _).1,(changeFile _ _ _).2.1⟩

private theorem regularWritePacket {k : KernelData} {table} (d : DescriptorContext k table) (space buf count)
    (parent : ParentWriter k) {c last : Context} {out} (before : c.kernel = k)
    (ran : (Write.executeFile d space buf count).run c = .ok (out,last)) : ScalarReadPacket k last.kernel out := by
  obtain ⟨v,rfl,normal⟩ := regularWriteValue d space buf count ran
  have keeps : Files.WriteActions.KernelKeeps (WriteRows k) SendSignal.sendFileSizeSignal := by
    intro ctx after x rows run
    rw [(parent.frame rows).sizeSignal] at run
    cases run; exact rows
  obtain ⟨_,_,rows⟩ := Files.WriteActions.file_kernel_result (base := WriteRows k) (post := fun _ u => u.current = k.current ∧ u.tasks = k.tasks)
    d space buf count keeps (fun _ _ h => ⟨h.current,h.tasks⟩) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩)
    (fun ctx _ _ choice => fileRows ctx choice) (before ▸ WriteRows.refl _) ran
  exact .returned normal rows.1 rows.2

private abbrev WritePass := privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
private abbrev NotifyAfter := privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
private abbrev NotifyReaders := privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
private abbrev SetPipe := privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
private abbrev WriteResult := privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

/-- Pipe copies with a live reader never send a signal. -/
private def PlainWrite (k u : KernelData) (out : Outcome) := ScalarReadPacket k u out ∧ u.processes = k.processes
private def PipeAction (op : SysM Outcome) : Prop := ∀ {c last out}, op.run c = .ok (out,last) → PlainWrite c.kernel last.kernel out

private def RowsKept {α : Type} (op : SysM α) : Prop :=
  ∀ {c last x}, op.run c = .ok (x,last) → WriteRows c.kernel last.kernel

private theorem pipeBind {α : Type} {op : SysM α} {tail : α → SysM Outcome} {p : α → Prop}
    (rows : RowsKept op) (produced : Produces op p) (final : ∀ x, p x → PipeAction (tail x)) : PipeAction (op >>= tail) := by
  intro c last out ran
  obtain ⟨x,m,head,more⟩ := Contracts.Attempt.run_bind_ok ran
  obtain ⟨packet,groups⟩ := final x (produced head) more
  have keep := rows head
  exact ⟨packet.transport keep.current keep.tasks rfl rfl,groups.trans keep.groups⟩

private theorem pipeSeq {α : Type} {op : SysM α} {tail : α → SysM Outcome}
    (rows : RowsKept op) (final : ∀ x, PipeAction (tail x)) : PipeAction (op >>= tail) :=
  pipeBind (p := fun _ => True) rows (fun _ => trivial) (fun x _ => final x)

private theorem pipeRet (v : BitVec 64) (normal : NormalValue v) : PipeAction (pure (.returns v)) := by
  rintro _ _ _ ⟨⟩; exact ⟨.returned normal rfl rfl,rfl⟩

private theorem pipeResult (n : Nat) (e : Errno) (bound : n ≤ Files.maxRwCount) (normal : NormalValue e.result) :
    PipeAction (pure (.returns (WriteResult n e))) := by
  apply pipeRet
  change Errno.restartCode? (if n == 0 then e.result else BitVec.ofNat 64 n) = none
  split <;> first | exact normal | exact ordinaryByteCount bound

private theorem pipeBlocking (w : Wait) : PipeAction (block w) := by
  intro c last out ran
  obtain ⟨rfl,tid,t,en,sel,hit,phase,upd⟩ := Contracts.Attempt.block_run_frame ran
  refine ⟨.blocked (wait := w) sel hit phase (upd ▸ rfl) (by rw [upd]; simp [task?_setTask]),upd ▸ rfl⟩

private theorem rowsReads {α : Type} {op : SysM α} (kept : ProvableZdr.Gate.Proof.Walk.Reads op) :
    RowsKept op := fun h => (kept h) ▸ WriteRows.refl _

private theorem rowsSetPipe (id p) : RowsKept (SetPipe id p) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
private theorem rowsReaders (id) : RowsKept (NotifyReaders id) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
private theorem rowsNotify (id) : RowsKept (NotifyAfter id true) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem pipeIf {p : Prop} [Decidable p] {a b : SysM Outcome} (yes : PipeAction a) (no : PipeAction b) :
    PipeAction (if p then a else b) := by split <;> assumption

private theorem rowsIf {α : Type} {p : Prop} [Decidable p] {a b : SysM α} (yes : RowsKept a) (no : RowsKept b) :
    RowsKept (if p then a else b) := by split <;> assumption

private def ChunkFits (n : Nat) (acc : PipeWriteAcc) (left : Nat) : Prop :=
  acc.2.2.1 + left ≤ n ∧ ∀ e, acc.2.2.2 = some e → e = .ENOMEM ∨ e = .EFAULT

private theorem pipeLoop (pipe : LinuxUser.Pipe) (n : Nat) (bs : List UserBuffer)
    (step : Nat × Nat → PipeWriteAcc → SysM (ForInStep PipeWriteAcc))
    (tail : PipeWriteAcc → SysM Outcome)
    (reads : ∀ x st, ProvableZdr.Gate.Proof.Walk.Reads (step x st))
    (each : ∀ x st rest, ChunkFits n st (x.1 + rest) →
      Produces (step x st) (fun | .done next => ChunkFits n next 0 | .yield next => ChunkFits n next rest))
    (finish : ∀ st, ChunkFits n st 0 → PipeAction (tail st)) :
    PipeAction (forIn (pipe.writeChunks n true).zipIdx ((bs,pipe,0,none) : PipeWriteAcc) step >>= tail) := by
  refine @pipeBind _ _ _ _ ?_ (produces_loop _ _ _ (ChunkFits n) ?_ ?_) finish
  · exact rowsReads (Quiet.Handlers.reads_forIn _ _ _ reads)
  · exact ⟨by simpa using chunks_bound_of_pass pipe n true,fun _ eq => by cases eq⟩
  · intro item acc rest fits c mid outcome ran
    have h := each item acc rest fits ran
    cases outcome <;> exact h

private theorem pipeNotifyReturned (id : PipeId) (v : BitVec 64) (normal : NormalValue v) :
    PipeAction (do NotifyAfter id true; return .returns v) := pipeSeq (rowsNotify _) (fun _ => pipeRet _ normal)

private theorem pipeFailureTail {α : Type} {tail : α → SysM Outcome} (e : Stop) :
    PipeAction ((throw e : SysM α) >>= tail) := by intro c last out ran; contradiction

private theorem successRowsGet {α : Type} (x : α) : RowsKept (pure x) := rowsReads (ProvableZdr.Gate.Proof.Walk.Reads.ret _)

open ProvableZdr.Gate.FrameProofs in
private theorem rowsPassSetPipe (id p) : RowsKept (PipePass.setPipe id p) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

open ProvableZdr.Gate.FrameProofs in
private theorem rowsPassReaders (id) : RowsKept (PipePass.notifyReaders id) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

open ProvableZdr.Gate.FrameProofs in
private theorem rowsPassNotify (id) : RowsKept (PipePass.notifyAfterWrite id true) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

open ProvableZdr.Gate.FrameProofs in
private theorem pipePassResult (n : Nat) (e : Errno) (bound : n ≤ Files.maxRwCount) (normal : NormalValue e.result) :
    PipeAction (pure (.returns (PipePass.writeResult n e))) := by
  apply pipeRet
  change Errno.restartCode? (if n == 0 then e.result else BitVec.ofNat 64 n) = none
  split <;> first | exact normal | exact ordinaryByteCount bound

open ProvableZdr.Gate.Proof.Walk ProvableZdr.Gate.FrameProofs in
/-- The first pass, through its public restatement (`PipePass.writePassChoice_eq`): the reply's
`WriteChoice` (lean-x86), then the copy loop over the failure it injects
(`PipePass.passTail`), whose `O_DIRECT` packet gap is a stop. -/
private theorem pipeReaderPass {c last : Context} {f opened id bs n out} (bound : n ≤ Files.maxRwCount)
    (reader : c.kernel.pipeHasReader id = true)
    (ran : (WritePass f opened id bs n 0 true).run c = .ok (out,last)) : PlainWrite c.kernel last.kernel out := by
  have restated : WritePass f opened id bs n 0 true = PipePass.writePass f opened id bs n 0 true := by
    rw [← PipePass.writePassChoice_eq]; rfl
  rw [restated] at ran
  unfold PipePass.writePass at ran
  obtain ⟨pipe,mid,lookup,tail⟩ := Contracts.Attempt.run_bind_ok ran
  have same : mid = c := by
    unfold PipePass.pipeOf at lookup
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at lookup
    split at lookup <;> cases lookup; rfl
  subst mid
  have next := Transfers.run_get_bind tail
  rw [ite_eq_right (show ¬ (!c.kernel.pipeHasReader id) = true by rw [reader]; decide)] at next
  refine pipeSeq (rowsReads (SocketReply.Low.R.rPipeWriteChoice _)) (fun choice => ?_) next
  generalize PipePass.failureOf choice = failure
  unfold PipePass.passTail
  apply pipeLoop
  · rintro ⟨size,index⟩ ⟨buffers,p,placed,stopped⟩
    repeat' first | with_reducible exact Quiet.Handlers.reads_readBuffers _ _ _ | reads_step
  · rintro ⟨size,index⟩ ⟨buffers,p,placed,stopped⟩ rest ⟨fits,errors⟩
    dsimp only at fits errors ⊢
    try simp only [Nat.zero_add]
    repeat' (try dsimp only) <;> first
      | with_reducible apply produces_ret
      | with_reducible apply produces_throw
      | with_reducible refine produces_bind (fun _ => ?_)
      | split
    all_goals
      refine ⟨by dsimp only; omega,?_⟩
      intro e eq
      first
        | exact errors e eq
        | exact .inr (Option.some.inj eq).symm
        | exact .inl (Option.some.inj eq).symm
        | exact .inl (Option.some.inj (eq.symm.trans (beq_iff_eq.mp (by assumption))))
  · rintro ⟨buffers,p,placed,stopped⟩ ⟨fits,errors⟩
    dsimp only at fits errors ⊢
    try simp only [Nat.zero_add]
    have small : placed ≤ Files.maxRwCount := by omega
    have ordinary {e : Errno} (h : stopped = some e) : NormalValue e.result := by
      rcases errors e h with rfl | rfl <;> decide
    repeat' first
      | with_reducible exact pipeRet _ (ordinaryByteCount small)
      | with_reducible exact pipeResult _ _ small (ordinary rfl)
      | with_reducible exact pipeResult _ _ small (by decide)
      | with_reducible exact pipePassResult _ _ small (ordinary rfl)
      | with_reducible exact pipePassResult _ _ small (by decide)
      | with_reducible exact pipeBlocking _
      | with_reducible apply pipeIf
      | with_reducible refine pipeSeq (rowsSetPipe _ _) (fun _ => ?_)
      | with_reducible refine pipeSeq (rowsPassSetPipe _ _) (fun _ => ?_)
      | with_reducible refine pipeSeq (rowsPassNotify _) (fun _ => ?_)
      | with_reducible refine pipeSeq (rowsPassReaders _) (fun _ => ?_)
      | with_reducible refine pipeSeq (rowsIf (rowsPassReaders _) (successRowsGet _)) (fun _ => ?_)
      | with_reducible refine pipeSeq (rowsNotify _) (fun _ => ?_)
      | with_reducible refine pipeSeq (rowsReaders _) (fun _ => ?_)
      | with_reducible refine pipeSeq (rowsIf (rowsReaders _) (successRowsGet _)) (fun _ => ?_)
      | with_reducible refine pipeSeq (rowsReads Reads.task) (fun _ => ?_)
      | with_reducible refine pipeSeq (successRowsGet _) (fun _ => ?_)
      | with_reducible exact pipeFailureTail _
      | dsimp only
      | split

theorem pipeWriteWithReader {c last : Context} {file opened id buf count out}
    (reader : c.kernel.pipeHasReader id = true)
    (ran : (Pipe.write file opened id buf count).run c = .ok (out,last)) :
    ScalarReadPacket c.kernel last.kernel out ∧ last.kernel.processes = c.kernel.processes := by
  unfold Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran; exact ⟨.returned (by decide) rfl rfl,rfl⟩
  · exact pipeReaderPass (Nat.min_le_right _ _) reader ran

private def closedFirst (id : PipeId) (sent : Outcome) : SysM Outcome := do
  NotifyAfter id true
  if sent matches .exits then return .exits
  return .returns Errno.EPIPE.result

private theorem pipeClosedFirst {c last : Context} {f opened id buf count tid t out}
    (positive : min count.toNat Files.maxRwCount ≠ 0)
    (selected : c.kernel.current = some tid) (found : c.kernel.task? tid = some t)
    (closed : c.kernel.pipeHasReader id = false)
    (ran : (Pipe.write f opened id buf count).run c = .ok (out,last)) :
    ∃ sent mid, (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER).run c = .ok (sent,mid) ∧
      (closedFirst id sent).run mid = .ok (out,last) := by
  unfold Pipe.write at ran
  dsimp only at ran
  simp only [beq_iff_eq,positive,ite_false] at ran
  rw [Contracts.Reply.pipe_write_pass_def] at ran
  obtain ⟨q,m,getPipe,more⟩ := Contracts.Attempt.run_bind_ok ran
  have eq : m = c := by
    change ((do
      let some p := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
      pure p) : SysM LinuxUser.Pipe).run c = _ at getPipe
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at getPipe
    split at getPipe <;> cases getPipe; rfl
  subst m
  have body := Transfers.run_get_bind more
  have task : c.kernel.currentTask? = some t := by simp [KernelData.currentTask?,selected,found]
  have cur : getCurrent.run c = .ok (tid,c) := by simp [getCurrent,StateT.run_bind,selected]; rfl
  have row : getCurrentTask.run c = .ok (t,c) := by simp [getCurrentTask,StateT.run_bind,task]; rfl
  simp only [closed,Bool.not_false,ite_true,StateT.run_bind,cur,Contracts.Wire.ok_bind,row] at body
  change (((Tkill.send tid t Signal.SIGPIPE Signal.SI_USER).run c).bind _) = _ at body
  cases signal : (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER).run c with
  | error why => rw [signal] at body; cases body
  | ok pair =>
    obtain ⟨sent,mid⟩ := pair
    rw [signal] at body
    exact ⟨sent,mid,rfl,body⟩

private theorem pipeWriteParent {c last : Context} {f opened id buf count out} (parent : ParentWriter c.kernel)
    (ran : (Pipe.write f opened id buf count).run c = .ok (out,last)) : ScalarReadPacket c.kernel last.kernel out := by
  cases reader : c.kernel.pipeHasReader id with
  | true => exact (pipeWriteWithReader reader ran).1
  | false =>
    by_cases zero : min count.toNat Files.maxRwCount = 0
    · simp only [Pipe.write,zero,beq_self_eq_true,ite_true] at ran
      cases ran; exact .returned (by decide) rfl rfl
    · obtain ⟨t,found,_⟩ := parent.process.task
      obtain ⟨sent,m,signal,tail⟩ := pipeClosedFirst zero parent.current found reader ran
      rw [Contracts.Wire.pid1_drops_sigpipe parent.current found parent.process parent.quiet parent.actions] at signal
      cases signal
      exact (pipeNotifyReturned id _ (by decide : NormalValue Errno.EPIPE.result) tail).1

open Contracts.Wire Socket.Message LinuxUser.Socket

private def SendFits (a : SendAcc) : Prop :=
  a.2.1.completed + a.2.1.remaining ≤ Files.maxRwCount ∧
    ∀ out, a.1 = some out → ∃ v, out = .returns v ∧ NormalValue v

private theorem sendStopped {it : SocketTransfer} (bound : it.completed + it.remaining ≤ Files.maxRwCount)
    (e : Errno) (ok : NormalValue e.result) :
    NormalValue (if it.completed == 0 then e.result else BitVec.ofNat 64 it.completed) := by
  split
  · exact ok
  · exact ordinaryByteCount (by omega)

private theorem sendChunkChecked (id peer q i) (acc : SendAcc) (fit : SendFits acc) {c last : Context} {result}
    (ran : (sendChunk id peer q i acc).run c = .ok (result,last)) :
    WriteRows c.kernel last.kernel ∧ SendFits (match result with | .done next | .yield next => next) := by
  unfold sendChunk at ran
  obtain ⟨err,m,checked,tail⟩ := Contracts.Attempt.run_bind_ok ran
  have same := ProvableZdr.Gate.Proof.Walk.Reads.errors _ checked
  have back : WriteRows c.kernel m.kernel := same ▸ WriteRows.refl _
  cases err with
  | some e =>
    cases tail
    have allowed : e ∈ [Errno.ENOMEM] := by
      rcases error_answer_cases c [Errno.ENOMEM] with ⟨_,_,eq⟩ | ⟨_,_,mem,_,eq⟩ | ⟨_,_,eq⟩ <;> cases checked.symm.trans eq
      exact mem
    refine ⟨back,fit.1,?_⟩
    rintro _ ⟨⟩
    exact ⟨_,rfl,sendStopped fit.1 e (by simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed; subst allowed; decide)⟩
  | none =>
    dsimp only at tail
    obtain ⟨copy,m₂,gathered,tail⟩ := Contracts.Attempt.run_bind_ok tail
    -- lean-x86: a faulting copy reads its `EFAULT` answer and segment, then the copy.
    have peek (n : Nat) : ProvableZdr.Gate.Proof.Walk.Reads (peekAnswers n) := by
      unfold peekAnswers; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)
    have gatherReads (bs n) : ProvableZdr.Gate.Proof.Walk.Reads (gather bs n) := by
      unfold gather
      repeat' first
        | with_reducible exact Quiet.Handlers.reads_readBuffers _ _ _
        | with_reducible exact ProvableZdr.Gate.Proof.Walk.Reads.discard (Quiet.Handlers.reads_readBuffers _ _ _)
        | with_reducible exact ProvableZdr.Gate.Proof.Walk.Reads.discard ProvableZdr.Gate.Proof.Walk.Reads.answer
        | with_reducible exact peek _
        | with_reducible exact ProvableZdr.Gate.Proof.Walk.Reads.succeeds _
        | reads_step
    have moved : m₂.kernel = c.kernel := (gatherReads _ _ gathered).trans same
    cases copy with
    | none =>
      cases tail
      refine ⟨moved ▸ WriteRows.refl _,fit.1,?_⟩
      rintro _ ⟨⟩
      exact ⟨_,rfl,sendStopped fit.1 _ (by decide)⟩
    | some bytes =>
      cases tail
      have socketRows (i f) : WriteRows c.kernel (m₂.kernel.modifySocket i f) :=
        (moved ▸ WriteRows.refl _ : WriteRows c.kernel m₂.kernel).trans ⟨rfl,rfl,rfl,rfl,rfl⟩
      refine ⟨socketRows _ _,?_,fun _ eq => by cases eq⟩
      change acc.2.1.completed + min vsockMaxPacket (min acc.2.1.remaining acc.2.2) +
        (acc.2.1.remaining - min vsockMaxPacket (min acc.2.1.remaining acc.2.2)) ≤ Files.maxRwCount
      have := fit.1
      omega

private theorem sendLoopChecked (id peer q) (items : List Nat) (acc : SendAcc) (fit : SendFits acc)
    {c last : Context} {next} (ran : (forIn items acc (sendChunk id peer q)).run c = .ok (next,last)) :
    WriteRows c.kernel last.kernel ∧ SendFits next := by
  induction items generalizing c acc with
  | nil => cases ran; exact ⟨.refl _,fit⟩
  | cons i xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step,mid,one,more⟩ := Contracts.Attempt.run_bind_ok ran
    obtain ⟨rows,valid⟩ := sendChunkChecked id peer q i acc fit one
    cases step with
    | done _ => cases more; exact ⟨rows,valid⟩
    | yield st => obtain ⟨after,good⟩ := ih st valid more; exact ⟨rows.trans after,good⟩

private theorem sendWaitPacket {c last : Context} {it out} (parent : ParentWriter c.kernel)
    (bound : it.completed + it.remaining ≤ Files.maxRwCount)
    (ran : (waitForCredit it).run c = .ok (out,last)) : ScalarReadPacket c.kernel last.kernel out := by
  unfold waitForCredit at ran
  split at ran
  · cases ran; exact .returned (sendStopped bound _ (by decide)) rfl rfl
  · obtain ⟨t,mid,got,body⟩ := Contracts.Attempt.run_bind_ok ran
    obtain ⟨eq,found⟩ := Contracts.Attempt.getCurrentTask_run got
    subst mid
    have row : c.kernel.task? pid1 = some t := by simpa [KernelData.currentTask?,parent.current] using found
    have silent := parent.quiet.not_pending row
    simp only [silent,Bool.false_eq_true,ite_false] at body
    exact (pipeBlocking _ body).1

private theorem connectedWritePacket {c last : Context} {it id sock peer q out}
    (conn : Connected c it id sock peer q) (parent : ParentWriter c.kernel)
    (start : it.completed = 0) (bound : it.completed + it.remaining ≤ Files.maxRwCount)
    (ran : (Socket.Vsock.send it).run c = .ok (out,last)) :
    ScalarReadPacket c.kernel last.kernel out := by
  have off {b : Bool} : b ≠ true → b = false := by cases b <;> simp
  by_cases closed : (sock.shutdown.write || q.peerReadShut) = true
  · unfold Socket.Vsock.send at ran
    change (vsockHeld it.file >>= _).run c = _ at ran
    rw [StateT.run_bind,conn.held,ok_bind] at ran
    simp only [closed,ite_true,start,bind_pure] at ran
    rw [pid1_broken_pipe it.flags parent.current parent.process parent.quiet parent.actions] at ran
    cases ran
    exact .returned (by decide) rfl rfl
  · have pair := Bool.or_eq_false_iff.mp (off closed)
    by_cases port : (peer.port == -1) = true
    · unfold Socket.Vsock.send at ran
      change (vsockHeld it.file >>= _).run c = _ at ran
      rw [StateT.run_bind,conn.held,ok_bind] at ran
      simp only [pair.1,pair.2,Bool.or_self,Bool.false_eq_true,ite_false,anyPort_def,port,ite_true] at ran
      cases ran; exact .returned (by decide) rfl rfl
    rw [send_retry_loop conn pair.1 pair.2 (beq_eq_false_iff_ne.mp (off port)),
      Std.Legacy.Range.forIn_eq_forIn_range'] at ran
    obtain ⟨next,mid,loop,tail⟩ := Contracts.Attempt.run_bind_ok ran
    obtain ⟨rows,good⟩ := sendLoopChecked _ _ _ _ _ ⟨bound,fun _ eq => by cases eq⟩ loop
    cases output : next.1 with
    | some o =>
      rw [output] at tail
      cases tail
      obtain ⟨v,rfl,normal⟩ := good.2 _ output
      exact .returned normal rows.current rows.tasks
    | none =>
      rw [output] at tail
      dsimp only at tail
      split at tail
      · cases tail; exact .returned (ordinaryByteCount (by have := good.1; omega)) rows.current rows.tasks
      · exact (sendWaitPacket (parent.frame rows) good.1 tail).transport rows.current rows.tasks rfl rfl

open Contracts.Wire in
private theorem socketWritePacket {c last : Context} {it : SocketTransfer} {f id out}
    (file : c.kernel.openFiles.openFiles.get? it.file = some f) (target : f.target = .socket id)
    (vs : OnlyVsockSockets c.kernel) (parent : ParentWriter c.kernel) (start : it.completed = 0)
    (bound : it.completed + it.remaining ≤ Files.maxRwCount)
    (ran : (Socket.Transfer.send it).run c = .ok (out,last)) : ScalarReadPacket c.kernel last.kernel out := by
  unfold Socket.Transfer.send at ran
  obtain ⟨⟨sid,sock⟩,mid,held,tail⟩ := Contracts.Attempt.run_bind_ok ran
  unfold Socket.heldSocket at held
  simp only [StateT.run_bind,StateT.run_get,pure_bind,file,target,OpenTarget.testSocket] at held
  cases found : c.kernel.socket? id with
  | none => rw [found] at held; contradiction
  | some s =>
    rw [found] at held
    cases held
    obtain ⟨state,kind⟩ := vs _ _ found
    dsimp only at tail
    -- lean-x86: `protocolState` has the one `.vsock` case, which `dsimp` may already reduce.
    try simp only [kind,Bool.false_or] at tail
    split at tail
    · first | contradiction | (obtain ⟨_,_,thrown,_⟩ := Contracts.Attempt.run_bind_ok tail; cases thrown)
    · have grabbed : (vsockHeld it.file).run c = .ok ((id,sock,state),c) := by
        simp only [vsockHeld,Socket.heldSocket,StateT.run_bind,StateT.run_get,pure_bind,file,
          target,found,StateT.run_pure,kind,OpenTarget.testSocket]
        rfl
      cases state with
      | connected peer q =>
        exact connectedWritePacket ⟨⟨_,file,target⟩,found,kind⟩ parent start bound tail
      | unconnected | connecting | failed =>
        unfold Socket.Vsock.send at tail
        change (vsockHeld it.file >>= _).run c = _ at tail
        rw [StateT.run_bind,grabbed,ok_bind] at tail
        cases tail
        exact .returned (by decide) rfl rfl

open Syscalls.Files in
private theorem driverWriteReturn {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (req : TransferRequest) {c last : Context} {v}
    (ran : (method req).run c = .ok (v,last)) : ScalarReadPacket c.kernel last.kernel (.returns v) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  cases ran
  exact .returned (by unfold NullDevice.writeResult; split <;> first | decide | exact ordinaryByteCount (Nat.min_le_right _ _)) rfl rfl

open Syscalls.Files in
private theorem writeDenied {k : KernelData} {tab} (d : DescriptorContext k tab) (buf n : Nat)
    {c last : Context} {v} (ran : (checkWrite "write" d buf n).run c = .ok (.error v,last)) :
    Errno.restartCode? v = none := by
  unfold checkWrite at ran
  split at ran
  · obtain ⟨support,m,_,tail⟩ := Contracts.Attempt.run_bind_ok ran
    cases support <;> dsimp only at tail <;> repeat' first | (cases tail <;> decide) | split at tail
  · cases ran; decide

open Syscalls.Files in
private theorem writeOpsPacket {k : KernelData} {table} (d : DescriptorContext k table) (sp buf count)
    (access : WriteBuffer d (BitVec.toNat buf) (BitVec.toNat count))
    (plain : Transfers.TransferTarget d.openFile.target) {c last : Context} {out}
    (same : c.kernel = k) (vs : OnlyVsockSockets k) (errs : socketErrors k)
    (parent : ParentWriter k)
    (ran : (FileOperations.write d sp buf count access).run c = .ok (out,last)) : ScalarReadPacket k last.kernel out := by
  subst k
  unfold FileOperations.write at ran
  split at ran
  all_goals first
    | exact regularWritePacket d _ _ _ parent rfl ran
    | exact pipeWriteParent parent ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | contradiction
    | skip
  case h_5 file kind =>
    split at ran
    · obtain ⟨v,m,called,rest⟩ := Contracts.Attempt.run_bind_ok ran
      cases rest
      exact driverWriteReturn (by assumption) _ called
    · contradiction
  case h_6 id kind =>
    exact socketWritePacket d.openFilePresent kind vs parent rfl (by simpa only [Socket.Stream.scalar,Nat.zero_add] using Nat.min_le_right count.toNat maxRwCount) ran

private theorem writeBodyPacket {c last : Context} {out} (args : Syscalls.Files.Write.Arguments)
    (vs : OnlyVsockSockets c.kernel) (errs : socketErrors c.kernel) (targets : Transfers.CallerTargets c.kernel)
    (parent : ParentWriter c.kernel)
    (ran : (Syscalls.Files.Write.execute args).run c = .ok (out,last)) : ScalarReadPacket c.kernel last.kernel out := by
  unfold Syscalls.Files.Write.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c₁,ft,tail⟩ := Contracts.Attempt.run_bind_ok tail
  obtain ⟨rfl,tab⟩ := Transfers.run_getFileTable ft
  obtain ⟨sp,c₂,space,tail⟩ := Contracts.Attempt.run_bind_ok tail
  obtain ⟨d,c₃,fd,tail⟩ := Contracts.Attempt.run_bind_ok tail
  have source := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fd).trans (ProvableZdr.Gate.Proof.Walk.Reads.space space)
  cases d with
  | none => cases tail; exact .returned (by decide) (congrArg _ source) (congrArg _ source)
  | some d =>
    dsimp only at tail
    have plain := targets table d.descriptor d.entry d.openFile tab d.descriptorPresent d.openFilePresent
    obtain ⟨choice,c₄,checked,tail⟩ := Contracts.Attempt.run_bind_ok tail
    have same := (Transfers.checkedWrite _ _ _ _ checked).trans source
    cases choice with
    | error e => cases tail; exact .returned (writeDenied _ _ _ checked) (congrArg _ same) (congrArg _ same)
    | ok access => exact writeOpsPacket d sp _ _ access plain same vs errs parent tail

theorem parentWriteDirect {h s w answers r} (_inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : execute s.external 1 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    replySafe.Direct pid1 r := by
  let raw := Engine.syscallArguments call.entry.context
  let handler := fun a => growingStacks (Syscalls.Files.Write.execute (Syscalls.Files.Write.Arguments.decode a))
  have route : catalog.lookup 1 = some handler := rfl
  have body {last out} (run : (handler raw).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = .ok (out,last)) :
      ScalarReadPacket s.external last.kernel out := by
    apply KernelFrame.stack_retries (Q := fun o u => ScalarReadPacket s.external u o) _ run
    intro c m o growth attempt
    have tables := CopyGrowth.kernel_after_growth growth
    have vs : OnlyVsockSockets c.kernel := by rw [tables]; exact src.machine.sockets
    have errors : socketErrors c.kernel := by rw [tables]; exact src.extra.stop.sockets.2
    have targets : Transfers.CallerTargets c.kernel := by rw [tables]; exact KernelFrame.callerTargets src.machine call
    have parent : ParentWriter s.external := ⟨call.selected,src.machine.pid1.pid1Process,src.machine.pid1.pid1Quiet,src.machine.defaultActions⟩
    have rows : WriteRows s.external c.kernel := by rw [tables]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact (writeBodyPacket _ vs errors targets (parent.frame rows) attempt).transport rows.current rows.tasks rfl rfl
  obtain ⟨last,rawRun,_,tasks,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  have selected : r.kernel.current = s.external.current := by
    apply (ProvableZdr.Gate.Proof.Walk.dispatch_rel (R := fun k => k.current = s.external.current)
      (post := fun _ => True) route (fun {_ _} walk => ?_) (fun yes frame => frame.current.trans yes) ran).1
    cases body walk <;> exact ⟨by assumption,trivial⟩
  generalize out : r.outcome = o at rawRun
  cases body rawRun with
  | returned ordinary cur same =>
    exact parentReturn src call out ordinary (selected.trans call.selected)
      (by simpa only [KernelData.task?,tasks,same] using (pendingSyscall_lookup call).2.1)
  | @blocked tid t entry wait sel found phase cur after =>
    cases call.selected.symm.trans sel
    exact blockedDescriptor out (selected.trans call.selected) (task := {t with phase := .blocked entry wait})
      (by simpa only [KernelData.task?,tasks] using after) rfl

/-- Successful reporter writes either follow the ordinary transfer path, queue
SIGPIPE on the caller, or commit the caller's process to exit. -/
private inductive ChildWritePacket (k : KernelData) (tid : Tid) (u : KernelData) : Outcome → Prop where
  | plain {out} : ScalarReadPacket k u out → u.processes = k.processes → ChildWritePacket k tid u out
  | queued (info : Signal.Info) : info.number = Signal.SIGPIPE → u.current = k.current →
      u.tasks = (k.modifyTask tid fun t => {t with pendingSignals := t.pendingSignals ++ [info]}).tasks →
      u.processes = k.processes → ChildWritePacket k tid u (.returns Errno.EPIPE.result)
  | died : u.current = none → (u.task? tid).any (·.exitWork.isNone) = false → ChildWritePacket k tid u .exits

private theorem ChildWritePacket.after {k tid m u out} (packet : ChildWritePacket k tid m out)
    (current : u.current = m.current) (tasks : u.tasks = m.tasks) (groups : u.processes = m.processes) :
    ChildWritePacket k tid u out := by
  cases packet with
  | plain kv grp => exact .plain (kv.transport rfl rfl current tasks) (groups.trans grp)
  | queued i num cur row grp => exact .queued i num (current.trans cur) (tasks.trans row) (groups.trans grp)
  | died cur gone => exact .died (current.trans cur) (by simpa only [KernelData.task?,tasks] using gone)

private theorem pipeWriteChild {c last : Context} {f opened id buf count out h s tid}
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (rows : WriteRows s.external c.kernel)
    (ran : (Pipe.write f opened id buf count).run c = .ok (out,last)) :
    ChildWritePacket s.external tid last.kernel out := by
  have plain {out m} (p : PlainWrite c.kernel m out) : ChildWritePacket s.external tid m out :=
    .plain (p.1.transport rows.current rows.tasks rfl rfl) (p.2.trans rows.groups)
  cases reader : c.kernel.pipeHasReader id with
  | true => exact plain (pipeWriteWithReader reader ran)
  | false =>
    by_cases zero : min count.toNat Files.maxRwCount = 0
    · simp only [Pipe.write,zero,beq_self_eq_true,ite_true] at ran
      cases ran; exact plain ⟨.returned (by decide) rfl rfl,rfl⟩
    have row : c.kernel.task? tid = some call.task := by
      simpa only [KernelData.task?,rows.tasks] using (pendingSyscall_lookup call).2.1
    obtain ⟨sent,m,signal,tail⟩ := pipeClosedFirst zero (rows.current.trans call.selected) row reader ran
    unfold Tkill.send at signal
    obtain ⟨delivery,prepared,prep,rest⟩ := Contracts.Attempt.run_bind_ok signal
    have same := io_prepare_kernel (Or.inl rfl) tid call.task Signal.SI_USER c prepared delivery prep
    cases delivery with
    | dropped ret =>
      cases rest
      cases tail
      exact .plain (.returned (by decide) ((congrArg KernelData.current same).trans rows.current)
        ((congrArg KernelData.tasks same).trans rows.tasks)) ((congrArg KernelData.processes same).trans rows.groups)
    | queued info =>
      obtain ⟨_,_,queued,done_⟩ := Contracts.Attempt.run_bind_ok rest
      cases queued; cases done_; cases tail
      refine .queued info (prepare_queued_number prep) ((congrArg KernelData.current same).trans rows.current) ?_
        ((congrArg KernelData.processes same).trans rows.groups)
      change (prepared.kernel.modifyTask tid _).tasks = _
      simp only [KernelData.modifyTask,same,rows.tasks]
    | fatal =>
      obtain ⟨_,facts⟩ := src.machine.procs
      have found := (pendingSyscall_lookup call).2.1
      obtain ⟨p,gp⟩ := Procs.row_process facts.tasks found
      have child : call.task.process ≠ .namespaceInit := by
        rw [facts.leaders _ _ found]
        exact fun eq => other (congrArg ProcessId.leaderTid eq)
      obtain ⟨pt,pid1Row,init,_⟩ := src.machine.pid1.pid1Process.task
      have group : prepared.kernel.process? call.task.process = some p := by
        simpa only [same,KernelData.process?,rows.groups] using gp
      have peer : prepared.kernel.task? pid1 = some pt := by simpa only [same,KernelData.task?,rows.tasks] using pid1Row
      have on : prepared.kernel.currentTask? = some call.task := by
        simp [KernelData.currentTask?,same,rows.current,call.selected,row]
      have got : getCurrentTask.run prepared = .ok (call.task,prepared) := by
        simp [getCurrentTask,StateT.run_bind,on]; rfl
      rw [StateT.run_bind,got,Contracts.Wire.ok_bind] at rest
      let status := ExitStatus.killed Signal.SIGPIPE false
      let killed := VM.startGroupExitMembers prepared.kernel call.task.process p status (prepared.kernel.threadsInOrder call.task.process)
      have kill : (SendSignal.killCaller call.task.process Signal.SIGPIPE).run prepared = .ok (.exits,{prepared with kernel := killed}) :=
        fatal_run_with_peer (ctx := prepared) status group (Procs.fatal_has_peer peer init child)
          (by simp [ProcessId.requireNotGlobalInit,child])
      cases rest.symm.trans kill
      cases tail
      refine .died rfl ?_
      have exited := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseGroup
        ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases.group_dead) (proc := p) status (show prepared.kernel.task? tid = some call.task from same ▸ row)
      cases existsRow : killed.task? tid with
      | none => change (killed.task? tid).any _ = false; rw [existsRow]; rfl
      | some t =>
        change (killed.task? tid).any _ = false
        rw [existsRow]
        simpa only [Option.any_some,Option.isNone_eq_false_iff] using Option.isSome_iff_ne_none.mpr (exited t existsRow)

private theorem queuedDescriptorReturn {h s tid r} (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid)
    (child : tid ≠ pid1) (out : r.outcome = .returns Errno.EPIPE.result) (info : Signal.Info)
    (sig : info.number = Signal.SIGPIPE) (selected : r.kernel.current = some tid)
    (tasks : r.kernel.tasks = (s.external.modifyTask tid fun t => {t with pendingSignals := t.pendingSignals ++ [info]}).tasks)
    (groups : r.kernel.processes = s.external.processes) : Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨proc,group⟩ := Procs.row_process facts.tasks found
  obtain ⟨parent,peer,parentId,_⟩ := src.machine.pid1.pid1Process.task
  let queued := {call.task with pendingSignals := call.task.pendingSignals ++ [info]}
  have lookup (id) : r.kernel.task? id = (s.external.modifyTask tid fun t => {t with pendingSignals := t.pendingSignals ++ [info]}).task? id := by
    simp only [KernelData.task?,tasks]
  have row : r.kernel.task? tid = some queued := by rw [lookup,task?_modifyTask,ite_eq_left rfl,found]; rfl
  obtain ⟨next,pending,same,_⟩ := pendingSyscall?_of selected row (show queued.phase = .syscall call.entry from phase)
  have owner : call.task.process ≠ .namespaceInit := by
    rw [facts.leaders _ _ found]; exact fun eq => child (congrArg ProcessId.leaderTid eq)
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source src.machine.childCalls.rseq,
    ite_true,out,show Errno.restartCode? Errno.EPIPE.result = none by decide,Option.isSome_none,Bool.false_eq_true,ite_false,pending]
  let ret := Engine.resumeSyscall {s with external := r.kernel} next (Engine.returnFromSyscall next.entry Errno.EPIPE.result)
  let resumed := {next.task with phase := .user}
  have after : ret.external.task? tid = some resumed := by simp [ret,resumed,Engine.resumeSyscall,task?_setTask]
  change Quiet.SafeResult (Engine.deliverSignals P ret tid r.events)
  apply childDelivery after (proc := proc)
  · change r.kernel.process? next.task.process = some proc
    simpa only [same,queued,KernelData.process?,groups] using group
  · change next.task.rseqNotify = false
    simpa only [same,queued] using src.extra.prefixRest.noNotify _ _ found
  · change next.task.process ≠ _
    simpa only [same,queued] using owner
  · have before : r.kernel.task? pid1 = some parent := by rw [lookup,task?_modifyTask,ite_eq_right child]; exact peer
    have atParent : ret.external.task? pid1 = some parent := by
      simpa only [ret,Engine.resumeSyscall,task?_setTask,ite_eq_right child] using before
    rw [atParent]; exact congrArg some parentId
  · exact src.machine.defaultActions _ _ group
  · intro i mem
    rcases mem with inside | shared
    · change i ∈ next.task.pendingSignals at inside
      simp only [same,queued,List.mem_append,List.mem_singleton] at inside
      rcases inside with old | rfl
      · exact src.extra.stop.signals _ _ _ found group _ (.inl old)
      · rw [sig]; decide
    · exact src.extra.stop.signals _ _ _ found group _ (.inr shared)

private theorem childPacketSafe {h s tid r} (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid)
    (other : tid ≠ pid1) (packet : ChildWritePacket s.external tid r.kernel r.outcome) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  generalize out : r.outcome = o at packet
  cases packet with
  | plain p groups =>
    cases p with
    | returned ordinary cur tasks => exact childDescriptorReturn src call other out ordinary (cur.trans call.selected) tasks groups
    | @blocked id t e wait selected found ph cur after =>
      cases selected.symm.trans call.selected
      apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe) src.machine.childCalls.rseq
      exact blockedDescriptor out (cur.trans call.selected) after rfl
  | queued info sig cur tasks groups => exact queuedDescriptorReturn src call other out info sig (cur.trans call.selected) tasks groups
  | died cur gone =>
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe) src.machine.childCalls.rseq
    simp only [replySafe.Direct,out,cur,gone]; rfl

/-- The status writer is the open description selected by the saved low 32 bits of RDI. -/
private def WrittenPipe (k : KernelData) (args : Write.Arguments) : Prop :=
  ∀ table e file, k.currentFileTable? = some table → table.descriptors.get? args.descriptor.toNat = some e →
    k.openFiles.openFiles.get? e.openFileId = some file → ∃ id, file.target = .pipe id

private theorem childWriteBody {h s tid c last out} (args : Write.Arguments) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (rows : WriteRows s.external c.kernel) (target : WrittenPipe c.kernel args)
    (ran : (Write.execute args).run c = .ok (out,last)) : ChildWritePacket s.external tid last.kernel out := by
  unfold Write.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c₁,ft,tail⟩ := Contracts.Attempt.run_bind_ok tail
  obtain ⟨rfl,tab⟩ := Transfers.run_getFileTable ft
  obtain ⟨sp,c₂,space,tail⟩ := Contracts.Attempt.run_bind_ok tail
  obtain ⟨d,c₃,fd,tail⟩ := Contracts.Attempt.run_bind_ok tail
  have source := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fd).trans (ProvableZdr.Gate.Proof.Walk.Reads.space space)
  cases d with
  | none =>
    have same : WriteRows s.external c₃.kernel := source ▸ rows
    cases tail
    exact .plain (.returned (by decide) same.current same.tasks) same.groups
  | some d =>
    dsimp only at tail
    obtain ⟨id,atPipe⟩ := target table d.entry d.openFile tab
      ((KfSigkill.descriptorContext_some fd) ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice,c₄,checked,tail⟩ := Contracts.Attempt.run_bind_ok tail
    have eq := (Transfers.checkedWrite _ _ _ _ checked).trans source
    have same : WriteRows s.external c₄.kernel := eq ▸ rows
    cases choice with
    | error v => cases tail; exact .plain (.returned (writeDenied _ _ _ checked) same.current same.tasks) same.groups
    | ok access =>
      dsimp only at tail
      unfold FileOperations.write at tail
      split at tail <;> rename_i kind <;> rw [atPipe] at kind <;> try (cases kind; done)
      cases kind
      exact pipeWriteChild src call other same tail

private theorem writtenPipe_of_fd {h s w tid} (source : KfSigkill.ChildWriteFd) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (number : Engine.syscallNumber call.entry.context = 1) :
    WrittenPipe s.external (.decode (Engine.syscallArguments call.entry.context)) := by
  intro table en file tab desc opened
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pre,f,tail,p,ph,cut,birth,_,walk⟩ := ChildTrack.incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨j,row⟩ := KfSigkill.setupRow_of_resumable walk gate saved
  have expected := (row _ saved).2.2.2.2.2.1
  have where_ := source inv src other gate cut birth walk call number
  have ft : s.external.fileTable? call.task.fileTable = some table := by
    simpa [KernelData.currentFileTable?,KernelData.currentTask?,call.selected,found] using tab
  change table.descriptors.get? ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some en at desc
  rw [where_] at desc
  have actual : descriptorFile? s tid p.statusFd = some file := by
    simp only [descriptorFile?,found,Option.bind_some,ft,desc,opened,Option.bind_eq_bind]
  cases Option.some.inj (actual.symm.trans expected)
  exact ⟨_,rfl⟩

/-- The only caller-specific input for write is the measured reporter fd. -/
theorem writeCompleted_of_childWriteFd (source : KfSigkill.ChildWriteFd) : Completed 1 := by
  apply writeCompleted_of_descriptors
  · intro h s w answers r inv src call _ _ _ ran
    exact parentWriteDirect inv src call ran
  · intro h s w tid answers r inv src call other gate _ number _ ran
    let raw := Engine.syscallArguments call.entry.context
    let handler := fun a => growingStacks (Write.execute (Write.Arguments.decode a))
    have route : catalog.lookup 1 = some handler := rfl
    have target := writtenPipe_of_fd source inv src call other gate number
    obtain ⟨mid,body,_,tasks,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
    have packet : ChildWritePacket s.external tid mid.kernel r.outcome := by
      apply KernelFrame.stack_retries (Q := fun o u => ChildWritePacket s.external tid u o) _ body
      intro c last o growth run
      have tables := CopyGrowth.kernel_after_growth growth
      have rows : WriteRows s.external c.kernel := by rw [tables]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      have atPipe : WrittenPipe c.kernel (Write.Arguments.decode raw) := by
        intro table en file tab desc opened
        have eqTable : c.kernel.currentFileTable? = s.external.currentFileTable? := by rw [tables] <;> rfl
        have eqFiles : c.kernel.openFiles = s.external.openFiles := by rw [tables] <;> rfl
        exact target table en file (eqTable.symm.trans tab) desc (eqFiles ▸ opened)
      exact childWriteBody _ src call other rows atPipe run
    have frame := (ProvableZdr.Gate.Proof.Walk.dispatch_rel (R := fun k => k.current = mid.kernel.current ∧ k.processes = mid.kernel.processes)
      (post := fun _ => True) route (fun {_ _} run => by cases Except.ok.inj (run.symm.trans body); exact ⟨⟨rfl,rfl⟩,trivial⟩)
      (fun p q => ⟨q.current.trans p.1,q.processes.trans p.2⟩) ran).1
    exact childPacketSafe src call other (packet.after frame.1 tasks frame.2)

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
