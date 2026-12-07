import ProvableZdr.Gate.Proof.Sub.KfChild.ReadPositiveResume
import ProvableZdr.Gate.Proof.Machine.Extra.ReadWaitKind
import ProvableZdr.Gate.Proof.Machine.ParentReadFirst
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipes

/-! # PID 1's read of an empty pipe returns no byte (`ReadEmpty`)

A PID-1 `read` on a pipe that holds no byte returns `0` (no writer), `EAGAIN` (non-blocking), an
access errno, or blocks; a retry returns `0` or blocks again on PID 1's own selection; an
interrupt returns `ERESTARTSYS`, which saves a restart code. So an observed result is at most `0`.
The walks are those of KfChild's `reply_read_value` and `resume_result_ne_zero`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

open Lean.Parser.Tactic in
local macro "unfold_pipe " n:ident " at " hyp:locationHyp : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe
    (`LinuxUser.Syscalls.Pipe ++ n.getId))) at $hyp:locationHyp)

/-- `block` returns `.blocked` and keeps the selection. -/
theorem block_current {w : Wait} {ctx out last} (ran : (block w).run ctx = .ok (out,last)) :
    out = .blocked ∧ last.kernel.current = ctx.kernel.current := by
  unfold block at ran
  obtain ⟨entry, mid, r1, r2⟩ := run_bind_ok ran
  have same : mid = ctx := by
    unfold getSyscallEntry at r1
    obtain ⟨t, m, g, r3⟩ := run_bind_ok r1
    have eq1 := (run_getCurrentTask g).1
    cases hph : t.phase <;> rw [hph] at r3 <;> cases r3
    exact eq1
  subst same
  obtain ⟨u, last', r4, r5⟩ := run_bind_ok r2
  obtain ⟨_, _, _, _, hk⟩ := run_modifyCurrentTask r4
  cases r5
  exact ⟨rfl, by rw [hk]; rfl⟩

/-- A read pass on an empty pipe returns `0` or blocks on the same selection. -/
theorem readPass_empty {c : Context} {file opened id q bs n first out last}
    (live : c.kernel.pipe? id = some q) (empty : q.isEmpty = true)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id bs n first).run c = .ok (out,last)) :
    (out = .returns 0 ∨ out = .blocked) ∧ last.kernel.current = c.kernel.current := by
  unfold_pipe readPass at ran
  rw [StateT.run_bind, Extra.KernelStop.pipe_lookup_run live] at ran
  dsimp only [bind, Except.bind] at ran
  simp only [empty, ite_true] at ran
  by_cases writer : c.kernel.pipeHasWriter id = true
  · by_cases nb : opened.hasFlag Files.OpenFlags.O_NONBLOCK = true
    · simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        StateT.pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        writer, nb] at ran
    · simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        StateT.pure, Except.bind, Except.pure, writer, nb, Bool.not_true, Bool.false_eq_true,
        ite_false] at ran
      exact ⟨.inr (block_current ran).1, (block_current ran).2⟩
  · simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.bind, Except.pure, writer] at ran
    exact ⟨.inl ran.1.symm, by rw [← ran.2]⟩

/-- A value a read with no byte can return. -/
def NonPositive (out : Outcome) : Prop := ∃ v : BitVec 64, out = .returns v ∧ v.toInt ≤ 0

/-- A pipe whose buffers hold no byte. -/
def NoBytes (k : KernelData) (id : PipeId) : Prop :=
  ∀ q, k.pipe? id = some q → q.buffers.flatMap (·.bytes) = []

/-- A read consumes nothing from buffers holding no byte. -/
theorem consumed_zero (q : LinuxUser.Pipe) (noBytes : q.buffers.flatMap (·.bytes) = []) (n copied : Nat) :
    q.consumedLength n copied = 0 := by
  unfold Pipe.consumedLength
  cases bs : q.buffers with
  | nil => rfl
  | cons b rest =>
    rw [bs] at noBytes
    have empty : b.bytes = [] := by simp at noBytes; exact noBytes.1
    simp [Pipe.consumedLength.go, empty]

/-- The value of a read that consumed nothing from a nonempty pipe. -/
theorem efault_value (q : LinuxUser.Pipe) (noBytes : q.buffers.flatMap (·.bytes) = []) (n copied : Nat) :
    NonPositive (.returns (if q.consumedLength n copied == 0 then Errno.EFAULT.result
      else BitVec.ofNat 64 (q.consumedLength n copied))) := by
  rw [consumed_zero q noBytes n copied]
  exact ⟨_, rfl, by decide⟩

theorem pipe_lookup_none {c : Context} {id : PipeId} (none : c.kernel.pipe? id = none) :
    ∃ why, ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id).run c = .error why := by
  refine ⟨.gap "pipe target is absent", ?_⟩
  change ((do
    let some p := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
    pure p) : SysM LinuxUser.Pipe).run c = _
  simp [StateT.run_bind, StateT.run_get, none]
  rfl

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem reads_count : Walk.Reads readCount := by
  unfold readCount; repeat' reads_step

/-- A retry pass on a nonempty pipe returns `EFAULT` or the consumed length (the walk of KfChild's
`resume_read_value`). -/
theorem readPass_nonempty {c : Context} {file opened id q bs n out last}
    (live : c.kernel.pipe? id = some q) (nonempty : q.isEmpty = false)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id bs n false).run c = .ok (out,last)) :
    ∃ copied, out = .returns (if q.consumedLength n copied == 0 then Errno.EFAULT.result
      else BitVec.ofNat 64 (q.consumedLength n copied)) ∧ last.kernel.current = c.kernel.current := by
  unfold_pipe readPass at ran
  rw [StateT.run_bind, Extra.KernelStop.pipe_lookup_run live, ok_bind] at ran
  simp only [nonempty,Bool.false_eq_true,ite_false,StateT.run_bind] at ran
  -- lean-x86: the pass reads the copied count, scatters that many bytes with
  -- `scatterWithCount buffers bytes copied` (discarding its `CopyEnd`), then bounds the count.
  cases rc : readCount.run c with
  | error err =>
    rw [rc] at ran
    contradiction
  | ok pair =>
  obtain ⟨copied,withCount⟩ := pair
  rw [rc,ok_bind] at ran
  cases sc : (Files.scatterWithCount bs (q.peek n) copied).run withCount with
  | error err =>
    rw [Contracts.Sink.discard_run_error sc] at ran
    contradiction
  | ok pair =>
  obtain ⟨ended,mid⟩ := pair
  rw [Contracts.Sink.discard_run sc,ok_bind] at ran
  by_cases bounded : copied ≤ (q.peek n).length
  case neg =>
    rw [Contracts.Sink.ofCount_run_over bounded] at ran
    contradiction
  rw [Contracts.Sink.ofCount_run bounded,ok_bind] at ran
  have quiet : Quiet c.kernel mid.kernel := by
    have counted : withCount.kernel = c.kernel := reads_count rc
    rw [← counted]
    exact Sub.KfChild.scatter_quiets bs (q.peek n) copied sc
  refine ⟨copied, ?_⟩
  simp only [StateT.run,StateT.bind,bind,Except.bind] at ran
  unfold_pipe setPipe at ran
  unfold_pipe notifyWriters at ran
  unfold_pipe notifyReaders at ran
  cases full : (q.isFull && decide ((q.consume (q.consumedLength n copied)).buffers.length < q.buffers.length)) <;>
    cases emptyAfter : (q.consume (q.consumedLength n copied)).isEmpty <;>
    simp [modifyKernel,setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,pure,
      modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,Except.bind,Except.pure,
      full,emptyAfter,StateT.pure] at ran ⊢
  all_goals exact ⟨ran.1.symm, by rw [← ran.2]; exact quiet.current⟩

/-- PID 1's first read pass on a pipe with no byte. -/
theorem pipe_read_nobytes {ctx final : Context} {out : Outcome} {file opened id addr count}
    (noBytes : NoBytes ctx.kernel id)
    (ran : (Syscalls.Pipe.read file opened id addr count).run ctx = .ok (out, final)) :
    NonPositive out ∨ out = .blocked := by
  by_cases zero : min count.toNat Files.maxRwCount = 0
  · unfold Syscalls.Pipe.read at ran
    unfold_pipe readIterator at ran
    simp [zero, StateT.run, pure, StateT.pure, Except.pure] at ran
    exact .inl ⟨0, ran.1.symm, by decide⟩
  cases found : ctx.kernel.pipe? id with
  | none =>
    obtain ⟨why, err⟩ := pipe_lookup_none found
    unfold Syscalls.Pipe.read at ran
    unfold_pipe readIterator at ran
    simp only [beq_iff_eq, zero, ite_false] at ran
    rw [StateT.run_bind, err] at ran
    cases ran
  | some q =>
    have nb := noBytes q found
    cases emptyQ : q.isEmpty with
    | false =>
      obtain ⟨copied, _, _, value, _⟩ :=
        Contracts.Sink.read_nonempty found emptyQ file opened addr count zero ran
      exact .inl (by rw [value]; exact efault_value q nb _ copied)
    | true =>
      unfold Syscalls.Pipe.read at ran
      unfold_pipe readIterator at ran
      simp only [beq_iff_eq, zero, ite_false] at ran
      rw [StateT.run_bind, Extra.KernelStop.pipe_lookup_run found] at ran
      dsimp only [bind, Except.bind] at ran
      cases w : ctx.kernel.pipeHasWriter id <;> cases nbf : opened.hasFlag Files.OpenFlags.O_NONBLOCK <;>
        simp only [StateT.run_bind, StateT.run_get, pure_bind, emptyQ, w, nbf, Bool.true_and,
          Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true] at ran <;>
        rw [show ∀ {α β : Type} (x : SysM α) (f : α → SysM β), (StateT.bind x f).run ctx = (x >>= f).run ctx
          from fun _ _ => rfl, StateT.run_bind, StateT.run_get] at ran <;>
        dsimp only [bind, Except.bind] at ran <;>
        dsimp only [pure, Except.pure] at ran <;>
        (try simp only [w, ite_true, ite_false, Bool.false_eq_true] at ran)
      · rcases (readPass_empty found emptyQ ran).1 with h | h
        · exact .inl ⟨0, h, by decide⟩
        · exact .inr h
      · rcases (readPass_empty found emptyQ ran).1 with h | h
        · exact .inl ⟨0, h, by decide⟩
        · exact .inr h
      · rcases (readPass_empty found emptyQ ran).1 with h | h
        · exact .inl ⟨0, h, by decide⟩
        · exact .inr h
      · simp [StateT.run, pure, StateT.pure, Except.pure] at ran
        exact .inl ⟨Errno.EAGAIN.result, ran.1.symm, by decide⟩

/-- PID 1's retry of a pipe read with no byte: a non-positive value, or blocked again on the same
selection. -/
theorem resume_read_nobytes {c : Context} {file opened id bs n out last}
    (openedAt : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (noBytes : NoBytes c.kernel id)
    (ran : (Pipe.resumeRead file bs n).run c = .ok (out,last)) :
    (NonPositive out ∨ out = .blocked) ∧ last.kernel.current = c.kernel.current := by
  have grab := Extra.KernelStop.held_pipe_run openedAt target
  unfold Pipe.resumeRead at ran
  rw [StateT.run_bind, grab] at ran
  dsimp only [bind,Except.bind] at ran
  cases found : c.kernel.pipe? id with
  | none =>
    obtain ⟨why, err⟩ := pipe_lookup_none found
    unfold_pipe readPass at ran
    rw [StateT.run_bind, err] at ran
    cases ran
  | some q =>
    cases emptyQ : q.isEmpty with
    | true =>
      obtain ⟨h, cur⟩ := readPass_empty found emptyQ ran
      rcases h with h | h
      · exact ⟨.inl ⟨0, h, by decide⟩, cur⟩
      · exact ⟨.inr h, cur⟩
    | false =>
      obtain ⟨copied, h, cur⟩ := readPass_nonempty found emptyQ ran
      exact ⟨.inl (by rw [h]; exact efault_value q (noBytes q found) n copied), cur⟩

/-- An interrupted pipe read returns `ERESTARTSYS`. -/
theorem interrupt_read_value {c : Context} {file opened id out last}
    (openedAt : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (ran : (Pipe.interruptRead file).run c = .ok (out,last)) :
    NonPositive out ∧ last.kernel.current = c.kernel.current := by
  have grab := Extra.KernelStop.held_pipe_run openedAt target
  unfold Pipe.interruptRead at ran
  rw [StateT.run_bind, grab] at ran
  dsimp only [bind,Except.bind] at ran
  rw [show ∀ {α β : Type} (x : SysM α) (f : α → SysM β), (StateT.bind x f).run c = (x >>= f).run c
    from fun _ _ => rfl] at ran
  cases found : c.kernel.pipe? id with
  | none =>
    obtain ⟨why, err⟩ := pipe_lookup_none found
    rw [StateT.run_bind, err] at ran
    cases ran
  | some q =>
    rw [StateT.run_bind, Extra.KernelStop.pipe_lookup_run found] at ran
    dsimp only [bind,Except.bind] at ran
    cases hq : q.isEmpty <;> cases hw : c.kernel.pipeHasWriter id <;>
      simp [hq, hw, StateT.run,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,throw,throwThe,
        MonadExceptOf.throw,StateT.lift,Except.bind,Except.pure,pure,StateT.pure] at ran
    exact ⟨⟨_, ran.1.symm, by decide⟩, by rw [← ran.2]⟩

/-! ## The reply -/

/-- PID 1's `read` handler on a pipe with no byte: an access errno, `0`, `EAGAIN`, `EFAULT`, or
blocked (the walk of KfChild's `reply_read_value`). -/
theorem reply_read_nobytes {s : KernelState} {raw : RawArguments} {answers cpu r file id}
    (selected : s.external.current = some pid1)
    (opened : descriptorFile? s pid1 (raw.arg1.setWidth 32).toNat = some file)
    (pipe : file.target = .pipe id) (noBytes : NoBytes s.external id)
    (ran : Syscalls.execute s.external 0 raw answers cpu = .ok r) :
    NonPositive r.outcome ∨ r.outcome = .blocked := by
  obtain ⟨ctx,final,tables,files,pipes,body⟩ := MarkerHistory.read_dispatch ran
  simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at opened
  obtain ⟨t,foundT,table,tableAt,entry,fd,opened⟩ := opened
  let a := Files.Read.Arguments.decode raw
  let d : Files.DescriptorContext ctx.kernel table := ⟨_,entry,file,fd,files ▸ opened⟩
  have ftab : ctx.kernel.currentFileTable? = some table := by
    rw [tables]; simpa [KernelData.currentFileTable?,KernelData.currentTask?,selected,foundT] using tableAt
  have tb : getFileTable.run ctx = .ok (table,ctx) := by
    simp [getFileTable,StateT.run_bind,ftab]; rfl
  have nb : NoBytes ctx.kernel id := fun q hq =>
    noBytes q (by simpa only [KernelData.pipe?, pipes] using hq)
  cases mp : ctx.kernel.currentSpace? with
  | none =>
    have missing : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace,StateT.run_bind,mp]; rfl
    simp only [Files.Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tb,
      ok_bind,
      missing] at body
    contradiction
  | some sp =>
    have space : getAddressSpace.run ctx = .ok (sp,ctx) := by
      simp [getAddressSpace,StateT.run_bind,mp]; rfl
    have look : (Files.descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) :=
      LinuxUserProofs.VM.descriptorContext_run _ _ _ entry file ctx fd (files ▸ opened)
    have base := body
    change (Files.Read.execute a).run ctx = _ at base
    simp only [Files.Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tb,space,
      ok_bind]
      at base
    change (((Files.descriptorContext? ctx.kernel table d.descriptor).run ctx).bind _) = _ at base
    rw [look] at base
    have denied {v : BitVec 64}
        (access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx = .ok (.error v,ctx)) :
        r.outcome = .returns v := by
      change ((Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx >>= _) = _ at base
      rw [access] at base
      exact (congrArg Prod.fst (Except.ok.inj base)).symm
    by_cases readable : file.Readable
    · by_cases range : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true
      · have handler := status_read_handler ctx d a rfl ftab mp pipe readable range
        change (Files.Read.execute a).run ctx = _ at body
        rw [handler] at body
        exact pipe_read_nobytes nb body
      · have access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx =
            .ok (.error Errno.EFAULT.result,ctx) := by
          simp [Files.checkRead,d,OpenFile.readable?,readable,Files.transferSupport,pipe,range]; rfl
        exact .inl ⟨_,denied access,by decide⟩
    · have access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx =
          .ok (.error Errno.EBADF.result,ctx) := by
        simp [Files.checkRead,d,OpenFile.readable?,readable]; rfl
      exact .inl ⟨_,denied access,by decide⟩

/-- A reply edge of PID 1's `read` on a pipe with no byte observes no positive value. -/
theorem reply_nonpositive {h w} {s u : KernelState} {answers es} {c : Call} {file : OpenFile}
    {id : PipeId} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1) (number : c.nr = 0)
    (opened : (Edge.mk s (.reply answers) u es).callFile c = some file)
    (pipe : file.target = .pipe id) (noBytes : NoBytes s.external id) {n : Int}
    (result : c.result = some n) : n ≤ 0 := by
  obtain ⟨r, raw, finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen parent
  obtain ⟨ref, source, nr, args, value⟩ := Contracts.Attempt.call_reply rfl seen
  obtain ⟨tid, cnr, cargs, cres⟩ := c
  simp only at parent number result nr args value raw
  subst parent number
  have zero : Engine.syscallNumber ref.entry.context = 0 := BitVec.eq_of_toNat_eq (by rw [← nr]; rfl)
  have ran : Syscalls.execute s.external 0 cargs answers (Engine.cpuInfo P) = .ok r := raw
  rcases reply_read_nobytes ref.selected (by simpa [Edge.callFile] using opened) pipe noBytes ran with
    ⟨v, out, le⟩ | blocked
  · have saved : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
        (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := by
      rw [zero, ← args]; exact ran
    obtain ⟨rows,_⟩ := Fields.Pid1.replyHandler_transfer inv mi ref source (by rw [zero]; decide) saved
    have quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false :=
      fun t hit => rows.quiet.not_pending hit
    have obs := (Cleanup.completed_reply_observation seen out quiet finish).1
    simp only at obs
    rw [obs] at result
    cases result
    exact le
  · have targets := KernelFrame.callerTargets mi ref
    obtain ⟨t, wt, got, ph⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst
      ProvableZdr.Gate.Proof.read_parked_phase) ref targets mi.sockets ran blocked
    have none := Contracts.Attempt.complete_blocked blocked
      (fun t' hit => ⟨_, _, (Option.some.inj (hit.symm.trans got)) ▸ ph⟩) finish
    rw [value, none] at result
    cases result

/-! ## The resume -/

/-- A resume edge of PID 1's `read` on a pipe with no byte observes no positive value. -/
theorem resume_nonpositive {h} {s u : KernelState} {answers es} {c : Call} {file : OpenFile}
    {id : PipeId} (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some c) (number : c.nr = 0)
    (opened : (Edge.mk s (.resume pid1 answers) u es).callFile c = some file)
    (pipe : file.target = .pipe id) (noBytes : NoBytes s.external id) {n : Int}
    (result : c.result = some n) : n ≤ 0 := by
  obtain ⟨r, handler, kernel⟩ := Contracts.Sink.resume_run_result step
  obtain ⟨_, t, entry, wait, source, blocked, nr, _, value⟩ :=
    Contracts.Attempt.call_resume (e := ⟨s,.resume pid1 answers,u,es⟩) rfl seen
  have noWrite := Extra.KernelStop.pid1_read_not_pipe_write stop
  obtain ⟨_, facts⟩ := mi.procs
  have held : ∃ fd, wait.references.head? = some fd ∧ s.external.openFiles.openFiles.get? fd = some file := by
    simp only [Edge.callFile, source, Task.heldWait, blocked, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff] at opened
    exact opened
  obtain ⟨fd, head, fileAt⟩ := held
  have read0 : (Engine.syscallNumber entry.context).toNat = 0 := nr ▸ number
  have gate := facts.waits pid1 t entry wait source blocked
  obtain ⟨bs, cnt, kind⟩ : ∃ bs n, Extra.KernelStop.PipeReadWait fd wait bs n := by
    cases wait with
    | pipeRead f b n =>
      simp only [Wait.references, List.head?_cons, Option.some.injEq] at head
      subst head
      exact ⟨_,_,.scalar b n⟩
    | pipeReadv f bs n =>
      simp only [Wait.references, List.head?_cons, Option.some.injEq] at head
      subst head
      exact ⟨_,_,.vector bs n⟩
    | pipeWrite f b n d => exact ((noWrite t entry _ source blocked read0).1 f b n d rfl).elim
    | pipeWritev f bs n d => exact ((noWrite t entry _ source blocked read0).2 f bs n d rfl).elim
    | socket sw =>
      cases sw with
      | vsock v =>
        have valid := stop.sockets.1
        unfold KernelData.socketWaitsValid at valid
        have mem : (pid1, t) ∈ s.external.tasks.toList :=
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr source
        have this := List.all_eq_true.mp valid _ mem
        simp only [Task.heldWait, blocked] at this
        simp only [Std.TreeMap.get?_eq_getElem?] at fileAt
        cases v <;>
          simp only [Wait.references, SocketWait.references, List.head?_cons, Option.some.injEq] at head <;>
          subst head <;>
          simp [SocketTable.socketWaitValid, SocketTable.waitSocket?, fileAt, pipe] at this
    | _ => first | (simp [Wait.references] at head; done) | exact gate.elim
  obtain ⟨g, m, task, entry', wait', post, found', phase', trace, same, pipes⟩ :=
    Sub.KfChild.resume_trace_pipes (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
      mi.sockets (fun t e w => facts.waits pid1 t e w) handler
  cases Option.some.inj (source.symm.trans found')
  cases blocked.symm.trans phase'
  obtain @⟨body,cx,mid,out,committed,es',chosen,start,ran,recorded,released⟩ := trace
  have cur : cx.kernel.current = some pid1 := by rw [start]; rfl
  have fileC : cx.kernel.openFiles.openFiles.get? fd = some file := by
    have files : cx.kernel.openFiles = s.external.openFiles := by rw [start]; exact same.openFiles
    rw [files]
    exact fileAt
  have nbC : NoBytes cx.kernel id := by
    intro q hq
    have rows : cx.kernel.pipes = s.external.pipes := by rw [start]; exact pipes
    exact noBytes q (by simpa only [KernelData.pipe?, rows] using hq)
  have cls : (NonPositive out ∨ out = .blocked) ∧ mid.kernel.current = some pid1 := by
    cases kind with
    | scalar b n =>
      cases chosen with
      | interrupt eq =>
        cases eq
        obtain ⟨np, cc⟩ := interrupt_read_value fileC pipe ran
        exact ⟨.inl np, cc.trans cur⟩
      | retry eq =>
        cases eq
        obtain ⟨np, cc⟩ := resume_read_nobytes fileC pipe nbC ran
        exact ⟨np, cc.trans cur⟩
      | signal eq => cases eq
    | vector bs n =>
      cases chosen with
      | interrupt eq =>
        cases eq
        obtain ⟨np, cc⟩ := interrupt_read_value fileC pipe ran
        exact ⟨.inl np, cc.trans cur⟩
      | retry eq =>
        cases eq
        obtain ⟨np, cc⟩ := resume_read_nobytes fileC pipe nbC ran
        exact ⟨np, cc.trans cur⟩
      | signal eq => cases eq
  have rows := Extra.KernelStop.tasks_after_release released
  obtain ⟨⟨v, rfl, le⟩ | rfl, curMid⟩ := cls
  · cases recorded with
    | returns tid task0 _ sel _ =>
      cases Option.some.inj (curMid.symm.trans sel)
      have atU : u.external.task? pid1 = some (Resume.returnedTask task0 entry wait v) := by
        rw [kernel]
        change r.kernel.tasks.get? pid1 = _
        rw [post.tasks, rows]
        change ((mid.kernel.setTask pid1 _).task? pid1) = _
        simp [task?_setTask]
      have obs : c.result = none ∨ c.result = some v.toInt := by
        rw [value]
        cases code : Errno.restartCode? v with
        | some x => left; simp [Contracts.Attempt.callValue, atU, Resume.returnedTask, code]
        | none => right; simp [Contracts.Attempt.callValue, atU, Resume.returnedTask, code,
            Contracts.Attempt.complete_rax]
      rcases obs with none | val
      · rw [none] at result; cases result
      · rw [val] at result; cases result; exact le
  · cases recorded with
    | blocked task0 entry0 reason current0 phase0 =>
      have atMid : mid.kernel.task? pid1 = some task0 := by
        simpa [KernelData.currentTask?, curMid] using current0
      have atU : u.external.task? pid1 = some task0 := by
        rw [kernel]
        change r.kernel.tasks.get? pid1 = _
        rw [post.tasks, rows]
        exact atMid
      have none : Contracts.Attempt.callValue u pid1 = none := by
        simp [Contracts.Attempt.callValue, atU, phase0]
      rw [value, none] at result
      cases result

/-! ## `ReadEmpty` -/

/-- `ReadEmpty` from the source's facts. -/
theorem readEmpty_core {h : List Edge} {w : Cursor} (e : Edge) (c : Call) (file : OpenFile)
    (id : PipeId) (n : Int) (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 0) (opened : e.callFile c = some file)
    (pipe : file.target = .pipe id) (empty : Llama2c.pipeBytes e.before id = [])
    (result : c.result = some n) : n ≤ 0 := by
  have noBytes : NoBytes e.before.external id := by
    intro q hq
    simpa [Llama2c.pipeBytes, hq] using empty
  obtain ⟨before, decision, after, events⟩ := e
  cases decision with
  | reply answers => exact reply_nonpositive inv src.machine step call who nr opened pipe noBytes result
  | resume tid answers =>
    have tidEq : tid = pid1 := (Contracts.Attempt.call_resume rfl call).1.symm.trans who
    subst tidEq
    exact resume_nonpositive src.machine src.extra.stop step call nr opened pipe noBytes result
  | _ => simp [Edge.call] at call

/-- `ReadEmpty`. -/
theorem readEmpty : ReadEmpty :=
  fun e c file id n inv step call who nr opened pipe empty result =>
    readEmpty_core e c file id n inv inv.sourceFacts step call who nr opened pipe empty result

end ProvableZdr.Gate.Proof.KfSigkill
