import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeDescriptor
import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Contracts.Wire.ReceiveResult
import ProvableZdr.Gate.Contracts.Wire.SendPacketLoop
import ProvableZdr.Gate.Proof.Sub.KfChild.ReadPositiveResume

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- The two scalar transfer handlers consult the caller's table and address
space before checking access to a buffer. -/
def MissingScalar (k : KernelData) (raw : RawArguments) : Prop :=
  ∃ table, k.currentFileTable? = some table ∧ k.currentSpace?.isSome = true ∧
    table.descriptors.get? (raw.arg1.setWidth 32).toNat = none

theorem missingScalarResult {s : KernelState} {tid nr answers r} (call : KernelData.PendingSyscall s.external tid)
    (clean : VM.NoKvm s.external) (scalar : nr = 0 ∨ nr = 1)
    (missing : MissingScalar s.external (Engine.syscallArguments call.entry.context))
    (ran : execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.outcome = .returns Errno.EBADF.result ∧ r.kernel = s.external := by
  obtain ⟨tab, table, someSpace, absent⟩ := missing
  obtain ⟨sp, space⟩ := Option.isSome_iff_exists.mp someSpace
  let raw := Engine.syscallArguments call.entry.context
  let c : Context := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩
  let before := {c with failedGrowths := some []}
  have caller : s.external.currentTask?.isSome = true := by
    simpa only [KernelData.currentTask?, call.selected, Option.bind_some] using call.present
  have via (body : RawArguments → SysM Outcome)
      (site : catalog.lookup nr = some (fun args => growingStacks (body args)))
      (packet : (body raw).run before = .ok (.returns Errno.EBADF.result, before)) :
      r.outcome = .returns Errno.EBADF.result ∧ r.kernel = s.external := by
    have grown := VM.growingStacks_run_ok _ c before _ packet
    have sweep := VM.withDriverReleaseOnReturn_run_returns _ c c _ grown clean.allKvmReferenced caller
    unfold Syscalls.execute at ran
    rw [site] at ran
    unfold runOutcome at ran
    change (do let (out, ctx) ← (withDriverReleaseOnReturn (growingStacks (body raw))).run c
               if !ctx.answers.isEmpty then throw (Stop.input .extra)
               pure (⟨out, ctx.kernel, ctx.events⟩ : Result)) = _ at ran
    rw [sweep] at ran
    dsimp only [bind, Except.bind] at ran
    split at ran <;> try contradiction
    cases ran
    exact ⟨rfl, rfl⟩
  rcases scalar with rfl | rfl
  · exact via (fun a => Syscalls.Files.Read.execute (.decode a)) rfl (read_missing_body table space absent)
  · exact via (fun a => Syscalls.Files.Write.execute (.decode a)) rfl (write_missing_body table space absent)

/-- A missing descriptor returns EBADF with both task and process tables intact. -/
theorem missingScalarSafe {h s tid nr answers r} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (scalar : nr = 0 ∨ nr = 1)
    (missing : MissingScalar s.external (Engine.syscallArguments call.entry.context))
    (ran : execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (check : ¬ replySafe.Direct tid r) : Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  obtain ⟨out, same⟩ := missingScalarResult call src.machine.pid1.noKvm scalar missing ran
  by_cases parent : tid = pid1
  · subst tid
    exact (check (parentReturn src call out (by decide) (same ▸ call.selected)
      (by rw [same]; exact (pendingSyscall_lookup call).2.1))).elim
  · exact childDescriptorReturn src call parent out (by decide) (same ▸ call.selected)
      (congrArg KernelData.tasks same) (congrArg KernelData.processes same)

/-- A read either resumes the same caller with an ordinary value or installs its wait. -/
inductive ScalarReadPacket (k u : KernelData) : Outcome → Prop where
  | returned {v} (normal : Errno.restartCode? v = none) (current : u.current = k.current)
      (tasks : u.tasks = k.tasks) : ScalarReadPacket k u (.returns v)
  | blocked {tid t entry wait} (selected : k.current = some tid) (before : k.task? tid = some t)
      (phase : t.phase = .syscall entry) (current : u.current = k.current)
      (after : u.task? tid = some {t with phase := .blocked entry wait}) : ScalarReadPacket k u .blocked

theorem ordinaryByteCount {n : Nat} (bound : n ≤ Files.maxRwCount) :
    Errno.restartCode? (BitVec.ofNat 64 n) = none := by
  apply VM.restartCode?_eq_none_of_lt
  change n ≤ 0x7ffff000 at bound
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ordinaryStopped {n : Nat} (bound : n ≤ Files.maxRwCount) {e : Errno}
    (ok : Errno.restartCode? e.result = none) :
    Errno.restartCode? (if n == 0 then e.result else BitVec.ofNat 64 n) = none := by
  split
  · exact ok
  · exact ordinaryByteCount bound

theorem ScalarReadPacket.transport {k g m u : KernelData} {out}
    (packet : ScalarReadPacket g m out) (cur₁ : g.current = k.current) (tasks₁ : g.tasks = k.tasks)
    (cur₂ : u.current = m.current) (tasks₂ : u.tasks = m.tasks) : ScalarReadPacket k u out := by
  cases packet with
  | returned normal cur tasks => exact .returned normal (cur₂.trans (cur.trans cur₁)) (tasks₂.trans (tasks.trans tasks₁))
  | @blocked tid t entry wait selected found phase cur after =>
    exact .blocked (wait := wait) (cur₁ ▸ selected) (by simpa only [KernelData.task?,tasks₁] using found)
      phase (cur₂.trans (cur.trans cur₁)) (by simpa only [KernelData.task?,tasks₂] using after)

private def ReadAction (op : SysM Outcome) : Prop :=
  ∀ {c last out}, op.run c = .ok (out,last) → ScalarReadPacket c.kernel last.kernel out

private def KeepCaller {α : Type} (op : SysM α) : Prop :=
  ∀ {c last v}, op.run c = .ok (v,last) → last.kernel.current = c.kernel.current ∧ last.kernel.tasks = c.kernel.tasks

private theorem readBind {α : Type} {op : SysM α} {tail : α → SysM Outcome}
    (kept : KeepCaller op) (next : ∀ x, ReadAction (tail x)) : ReadAction (op >>= tail) := by
  intro c last out ran
  obtain ⟨v,m,first,more⟩ := Contracts.Attempt.run_bind_ok ran
  exact (next v more).transport (kept first).1 (kept first).2 rfl rfl

private theorem readRet (v : BitVec 64) (ordinary : Errno.restartCode? v = none) :
    ReadAction (pure (.returns v)) := by
  rintro c last out ⟨⟩
  exact .returned ordinary rfl rfl

private theorem readBlock (w : Wait) : ReadAction (block w) := by
  intro c last out ran
  obtain ⟨rfl,tid,t,en,cur,found,phase,after⟩ := Contracts.Attempt.block_run_frame ran
  exact .blocked (wait := w) cur found phase (after ▸ rfl) (by rw [after]; simp [task?_setTask])

private theorem readIf {p : Prop} [Decidable p] {a b : SysM Outcome} (yes : ReadAction a) (no : ReadAction b) :
    ReadAction (if p then a else b) := by split <;> assumption

private theorem keepIf {α : Type} {p : Prop} [Decidable p] {a b : SysM α} (yes : KeepCaller a) (no : KeepCaller b) :
    KeepCaller (if p then a else b) := by split <;> assumption

private theorem keepLookup (id : PipeId) :
    KeepCaller ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  rintro c last q ran
  change ((do
    let some p := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
    pure p) : SysM LinuxUser.Pipe).run c = _ at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl,rfl⟩

private theorem keepPure {α : Type} (x : α) : KeepCaller (pure x) := by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem keepGet : KeepCaller (get : SysM Context) := by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem keepPipe (id p) : KeepCaller ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem keepWriters (id) : KeepCaller ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem keepReaders (id) : KeepCaller ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem readThrow {α : Type} (e : Stop) {tail : α → SysM Outcome} :
    ReadAction ((throw e : SysM α) >>= tail) := by
  intro c last out ran
  contradiction

private theorem keepScatter (bs bytes count) : KeepCaller (Files.scatterWithCount bs bytes count) := by
  intro c last x ran
  have q := Sub.KfChild.scatter_quiets bs bytes count ran
  exact ⟨q.current,q.tasks⟩

/-- An action that only reads keeps the caller. -/
private theorem keepReads {α : Type} {op : SysM α} (r : Walk.Reads op) : KeepCaller op := by
  intro c last v ran
  rw [r ran]
  exact ⟨rfl,rfl⟩

private theorem keepDiscard {α : Type} {op : SysM α} (h : KeepCaller op) : KeepCaller (discard op) := by
  intro c last v ran
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl] at ran
  obtain ⟨w,m,first,tail⟩ := Contracts.Attempt.run_bind_ok ran
  cases tail
  exact h first

/-- The read pass bounds the reply's copy count (`ReadChoice.ofCount`, lean-x86). -/
private theorem keepOfCount (available n : Nat) : KeepCaller (Pipe.ReadChoice.ofCount available n) :=
  keepReads (by unfold Pipe.ReadChoice.ofCount; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl))

private theorem readTail {op : SysM Outcome} (source : ReadAction op) :
    ReadAction (op >>= fun out => pure out) := by
  intro c last out ran
  obtain ⟨v,mid,first,tail⟩ := Contracts.Attempt.run_bind_ok ran
  cases tail; exact source first

expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass as pipeReadPass_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator as pipeReadIterator_def

private theorem readConsumed (q : LinuxUser.Pipe) (n copied : Nat) (bound : n ≤ Files.maxRwCount) :
    ReadAction (pure (.returns (BitVec.ofNat 64 (q.consumedLength n copied)))) :=
  readRet _ (ordinaryByteCount (Nat.le_trans (Contracts.Sink.consumedLength_bounds q n copied) (Nat.le_trans (Nat.min_le_left _ _) bound)))

private theorem pipeReadPassPacket (f opened id buffers n first) (bound : n ≤ Files.maxRwCount) :
    ReadAction ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id buffers n first) := by
  rw [pipeReadPass_def]
  repeat' first
    | with_reducible exact readRet _ (by decide)
    | with_reducible exact readBlock _
    | with_reducible exact readTail (readBlock _)
    | with_reducible exact readConsumed _ _ _ bound
    | with_reducible apply readIf
    | with_reducible refine readBind (keepLookup _) (fun x => ?_)
    | with_reducible refine readBind (keepScatter _ _ _) (fun x => ?_)
    | with_reducible refine readBind (keepReads ProvableZdr.Gate.Proof.SocketReply.Low.R.rReadCount) (fun x => ?_)
    | with_reducible refine readBind (keepDiscard (keepScatter _ _ _)) (fun x => ?_)
    | with_reducible refine readBind (keepOfCount _ _) (fun x => ?_)
    | with_reducible exact readThrow _
    | with_reducible refine readBind keepGet (fun x => ?_)
    | with_reducible refine readBind (keepPipe _ _) (fun x => ?_)
    | with_reducible refine readBind (keepWriters _) (fun x => ?_)
    | with_reducible refine readBind (keepReaders _) (fun x => ?_)
    | with_reducible refine readBind (keepPure _) (fun x => ?_)
    | (with_reducible refine readBind ?_ (fun x => ?_); apply keepIf <;> rintro _ _ _ ⟨⟩ <;> exact ⟨rfl,rfl⟩)
    | dsimp only
    | split

theorem pipeReadPacket (file opened id addr count) : ReadAction (Pipe.read file opened id addr count) := by
  unfold Pipe.read
  rw [pipeReadIterator_def]
  repeat' first
    | with_reducible exact readRet _ (by decide)
    | with_reducible exact pipeReadPassPacket _ _ _ _ _ _ (Nat.min_le_right _ _)
    | with_reducible apply readIf
    | with_reducible refine readBind (keepLookup _) (fun x => ?_)
    | with_reducible exact readThrow _
    | with_reducible refine readBind keepGet (fun x => ?_)
    | with_reducible refine readBind (keepPipe _ _) (fun x => ?_)
    | with_reducible refine readBind (keepWriters _) (fun x => ?_)
    | with_reducible refine readBind (keepReaders _) (fun x => ?_)
    | with_reducible refine readBind (keepPure _) (fun x => ?_)
    | dsimp only
    | split

open Socket.Message Contracts.Wire in
theorem connectedReadPacket {c last : Context} {it id sock peer q out}
    (conn : Connected c it id sock peer q)
    (quiet : ∀ t, c.kernel.currentTask? = some t → t.signalPending = false)
    (bound : it.completed + it.remaining ≤ Files.maxRwCount)
    (ran : (Socket.Vsock.receive it false).run c = .ok (out,last)) : ScalarReadPacket c.kernel last.kernel out := by
  have ordinary : ∀ v, out = .returns v → Errno.restartCode? v = none := by
    rintro v rfl
    by_cases queue : (!false && q.closing) = false ∧
        (!false && sock.shutdown.read) = false ∧ it.remaining ≠ 0 ∧ q.received.isEmpty = false
    · rcases receive_queue_cases conn false queue.1 queue.2.1 queue.2.2.1 queue.2.2.2 ran with
        ⟨next,rest,copies,eq⟩ | ⟨copied,next,rest,fault,eq⟩
      · cases eq
        apply ordinaryByteCount
        have := Nat.min_le_left it.remaining q.received.length
        omega
      · cases eq
        split <;> decide
    unfold Socket.Vsock.receive at ran
    change (vsockHeld it.file >>= _).run c = _ at ran
    rw [StateT.run_bind,conn.held,Contracts.Wire.ok_bind] at ran
    dsimp only at ran
    split at ran
    · cases ran; cases q.done <;> decide
    split at ran
    · cases ran; decide
    split at ran
    · split at ran
      · cases ran; decide
      · change ((if it.flags &&& MSG_DONTWAIT != 0 then pure _ else getCurrentTask >>= _) : SysM Outcome).run c = _ at ran
        split at ran
        · cases ran; exact ordinaryStopped (by omega) (by decide)
        · obtain ⟨t,mid,task,more⟩ := Contracts.Attempt.run_bind_ok ran
          obtain ⟨rfl,found⟩ := Contracts.Attempt.getCurrentTask_run task
          change ((if t.signalPending then pure _ else block _) : SysM Outcome).run mid = _ at more
          rw [quiet _ found] at more
          exact nomatch (Contracts.Attempt.block_run_frame more).1
    · simp_all
  obtain ⟨_, effect⟩ := receive_kernel_checked conn false ran
  cases effect with
  | returned tables => exact .returned (ordinary _ rfl) tables.current tables.tasks
  | blocked sel found phase written =>
    refine .blocked (wait := .socket (.vsock (.receive it))) sel found phase ?_ ?_
    · rw [written]; rfl
    · rw [written]; simp [task?_setTask]

open Contracts.Wire in
theorem socketReadPacket {c last : Context} {it : SocketTransfer} {f id out}
    (file : c.kernel.openFiles.openFiles.get? it.file = some f) (target : f.target = .socket id)
    (vs : OnlyVsockSockets c.kernel)
    (quiet : ∀ t, c.kernel.currentTask? = some t → t.signalPending = false)
    (bound : it.completed + it.remaining ≤ Files.maxRwCount)
    (ran : (Socket.Transfer.receive it).run c = .ok (out,last)) : ScalarReadPacket c.kernel last.kernel out := by
  unfold Socket.Transfer.receive at ran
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
        exact connectedReadPacket ⟨⟨_,file,target⟩,found,kind⟩ quiet bound tail
      | unconnected | connecting | failed =>
        unfold Socket.Vsock.receive at tail
        change (vsockHeld it.file >>= _).run c = _ at tail
        rw [StateT.run_bind,grabbed,ok_bind] at tail
        cases tail
        exact .returned (by decide) rfl rfl

open Syscalls.Files in
private theorem readFileEffect {k : KernelData} {table} (d : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k d) {c last : Context} {v}
    (same : c.kernel = k)
    (ran : (Read.effect k (.file d) choice).run c = .ok (v,last)) :
    ScalarReadPacket k last.kernel (.returns v) := by
  subst k
  cases choice with
  | failedBeforeTransfer failure =>
    cases ran
    exact .returned (by cases failure <;> decide) rfl rfl
  | transferred success =>
    change ((do
      let some next := c.kernel.copyToUser d.buffer (readTransferBytes c.kernel success.regular success.count.val)
        | throw .copyFaultWithinWritablePrefix
      applyEffect (.returning (BitVec.ofNat 64 success.count.val)
        (next.setOpenFileOffset d.entry.openFileId d.openFile (d.openFile.offset + success.count.val)))) :
        SysM (BitVec 64)).run c = _ at ran
    split at ran
    · rename_i next copied
      cases ran
      refine .returned (ordinaryByteCount ?_) (Quiet.copy copied).current (Quiet.copy copied).tasks
      have := success.count.bounded
      have := success.regular.bound_eq
      unfold transferBound at this
      omega
    · cases ran
  | stoppedDuringTransfer stop =>
    change ((do
      let some next := c.kernel.copyToUser d.buffer (readTransferBytes c.kernel stop.regular stop.copied.val)
        | throw .copyFaultWithinWritablePrefix
      if stop.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result next)
      else applyEffect (.returning (BitVec.ofNat 64 stop.copied.val)
        (next.setOpenFileOffset d.entry.openFileId d.openFile (d.openFile.offset + stop.copied.val)))) :
        SysM (BitVec 64)).run c = _ at ran
    split at ran
    · rename_i next copied
      split at ran
      · cases ran; exact .returned (by change Errno.restartCode? Errno.EFAULT.result = none; decide) (Quiet.copy copied).current (Quiet.copy copied).tasks
      · cases ran
        refine .returned (ordinaryByteCount ?_) (Quiet.copy copied).current (Quiet.copy copied).tasks
        have := stop.copied.property
        have := stop.regular.bound_eq
        unfold transferBound at this
        omega
    · cases ran

private theorem regularOutcome {k : KernelData} {table} (d : Syscalls.Files.Read.FileTarget.Context k table)
    (choice : Syscalls.Files.Read.FileTarget.Choice k d) :
    Execs.Outcomes (· = k) (fun out u => ScalarReadPacket k u out)
      (Outcome.returns <$> Syscalls.Files.Read.effect k (.file d) choice) := by
  intro c last out before ran
  rw [StateT.run_map] at ran
  cases eq : (Syscalls.Files.Read.effect k (.file d) choice).run c with
  | error stop => rw [eq] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [eq] at ran
    cases ran
    exact readFileEffect d choice before eq

open ProvableZdr.Gate.Proof.Walk Syscalls.Files in
private theorem fileChoiceReads (position : TransferPosition) (k : KernelData)
    (ctx : ReadTransferContext) (regular : Option (ReadRegularContext k ctx)) :
    Reads (readTransferChoice "read" position k ctx regular) := by
  unfold readTransferChoice
  repeat' first | with_reducible apply Reads.answer | reads_step

open ProvableZdr.Gate.Proof.Walk Syscalls.Files in
theorem regularReadPacket {k : KernelData} {table} (d : DescriptorContext k table) (sp buf count) :
    Execs.Outcomes (· = k) (fun out u => ScalarReadPacket k u out) (Read.executeFile d sp buf count) := by
  have plain (v : BitVec 64) (ordinary : Errno.restartCode? v = none) :
      Execs.Outcomes (· = k) (fun out u => ScalarReadPacket k u out) (pure (.returns v)) := by
    rintro c last out eq ⟨⟩
    subst k; exact .returned ordinary rfl rfl
  have device (metadata : FileMetadata) : Reads (gapOnDeviceNodeOrDevtmpfsFile "read" metadata) := by
    unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
    repeat' reads_step
  -- lean-x86: a regular file read first checks for an `O_DIRECT` description.
  have direct (call : String) (f : FileContext k table) : Reads (gapOnDirectTransfer call f) := by
    unfold gapOnDirectTransfer
    repeat' reads_step
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible exact regularOutcome _ _
    | with_reducible exact plain _ (by decide)
    | with_reducible apply Execs.Outcomes.stop_bind
    | with_reducible apply Execs.Outcomes.stop
    | with_reducible refine Execs.Outcomes.reads_bind (device _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (direct _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (fileChoiceReads _ _ _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (Reads.access ..) (fun _ => ?_)
    | dsimp only
    | split

theorem readCompleted_of_descriptor
    (held : ∀ {h s w answers r}, Invariant installed h s w → SourceFacts h s →
      ∀ call : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context = 0 →
      ¬ MissingScalar s.external (Engine.syscallArguments call.entry.context) →
      execute s.external 0 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      replySafe.Direct pid1 r) : Completed 0 := by
  intro h s w tid answers r inv src call pending turn nr ran ready nonrestore check
  obtain rfl := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  by_cases absent : MissingScalar s.external (Engine.syscallArguments call.entry.context)
  · exact missingScalarSafe src call (.inl rfl) absent ran check
  · exact (check (held inv src call pending nr absent ran)).elim

open Syscalls.Files in
private theorem driverReadReturn {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (req : TransferRequest) {c last : Context} {v}
    (ran : (method req).run c = .ok (v,last)) : ScalarReadPacket c.kernel last.kernel (.returns v) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  cases ran
  exact .returned (by unfold NullDevice.readResult; split <;> decide) rfl rfl

open Syscalls.Files in
private theorem readDenied {k : KernelData} {tab} (d : DescriptorContext k tab) (buf n : Nat)
    {c last : Context} {v} (ran : (checkRead "read" d buf n).run c = .ok (.error v,last)) :
    Errno.restartCode? v = none := by
  unfold checkRead at ran
  split at ran
  · obtain ⟨support,m,_,tail⟩ := Contracts.Attempt.run_bind_ok ran
    cases support <;> dsimp only at tail <;> repeat' first | (cases tail <;> decide) | split at tail
  · cases ran; decide

open Syscalls.Files in
private theorem readOpsPacket {k : KernelData} {table} (d : DescriptorContext k table) (sp buf count)
    (access : ReadBuffer d (BitVec.toNat buf) (BitVec.toNat count))
    (plain : Transfers.TransferTarget d.openFile.target) {c last : Context} {out}
    (same : c.kernel = k) (vs : OnlyVsockSockets k) (errs : socketErrors k)
    (quiet : ∀ t, k.currentTask? = some t → t.signalPending = false)
    (ran : (FileOperations.read d sp buf count access).run c = .ok (out,last)) : ScalarReadPacket k last.kernel out := by
  subst k
  unfold FileOperations.read at ran
  split at ran
  all_goals first
    | exact regularReadPacket d _ _ _ rfl ran
    | exact pipeReadPacket _ _ _ _ _ ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | contradiction
    | skip
  case h_6 file kind =>
    split at ran
    · obtain ⟨v,m,called,rest⟩ := Contracts.Attempt.run_bind_ok ran
      cases rest
      exact driverReadReturn (by assumption) _ called
    · contradiction
  case h_7 id kind =>
    split at ran
    · cases ran; exact .returned (by decide) rfl rfl
    · exact socketReadPacket d.openFilePresent kind vs quiet (by simpa only [Socket.Stream.scalar,Nat.zero_add] using Nat.min_le_right count.toNat maxRwCount) ran

theorem readBodyPacket {c last : Context} {out} (args : Syscalls.Files.Read.Arguments)
    (vs : OnlyVsockSockets c.kernel) (errs : socketErrors c.kernel) (targets : Transfers.CallerTargets c.kernel)
    (quiet : ∀ t, c.kernel.currentTask? = some t → t.signalPending = false)
    (ran : (Syscalls.Files.Read.execute args).run c = .ok (out,last)) : ScalarReadPacket c.kernel last.kernel out := by
  unfold Syscalls.Files.Read.execute at ran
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
    have same := (Transfers.checkedRead _ _ _ _ checked).trans source
    cases choice with
    | error e => cases tail; exact .returned (readDenied _ _ _ checked) (congrArg _ same) (congrArg _ same)
    | ok access => exact readOpsPacket d sp _ _ access plain same vs errs quiet tail

theorem readCompleted : Completed 0 := by
  apply readCompleted_of_descriptor
  intro h s w answers r inv src call pending nr held ran
  let raw := Engine.syscallArguments call.entry.context
  let handler := fun a => growingStacks (Syscalls.Files.Read.execute (Syscalls.Files.Read.Arguments.decode a))
  have route : catalog.lookup 0 = some handler := rfl
  have body {last out} (run : (handler raw).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = .ok (out,last)) :
      ScalarReadPacket s.external last.kernel out := by
    apply KernelFrame.stack_retries (Q := fun o u => ScalarReadPacket s.external u o) _ run
    intro c m o growth attempt
    have tables := CopyGrowth.kernel_after_growth growth
    have vs : OnlyVsockSockets c.kernel := by rw [tables]; exact src.machine.sockets
    have errors : socketErrors c.kernel := by rw [tables]; exact src.extra.stop.sockets.2
    have targets : Transfers.CallerTargets c.kernel := by rw [tables]; exact KernelFrame.callerTargets src.machine call
    have quiet (t : Task) (row : c.kernel.currentTask? = some t) : t.signalPending = false := by
      simp only [KernelData.currentTask?,growth.quiet.current,call.selected,Option.bind_some,KernelData.task?,growth.quiet.tasks] at row
      exact src.machine.pid1.pid1Quiet.not_pending row
    exact (readBodyPacket _ vs errors targets quiet attempt).transport growth.quiet.current growth.quiet.tasks rfl rfl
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

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
