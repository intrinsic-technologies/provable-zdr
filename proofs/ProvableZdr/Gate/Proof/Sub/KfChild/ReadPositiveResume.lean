import ProvableZdr.Gate.Proof.Sub.KfChild.ReadPositiveReply
import ProvableZdr.Gate.Proof.Machine.ResumeTrace
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseTaskRows
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

/-! A resumed PID-1 `read` on a nonempty pipe does not observe `0`. The wait is a pipe read: the
child, pause and sleep waits hold no description, a VSOCK wait's description is a socket
(`socketWaitsValid`), and a pipe write is excluded by the premise `noWrite`. The interrupt body
throws on a nonempty pipe; the retry returns `EFAULT` or the consumed length, which is positive
and below `maxRwCount` (the wait's count is bounded by `KernelStop.waitArgs`), on PID 1's own
selection, so the recorded phase parks that value or saves a restart code. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

open Lean.Parser.Tactic in
local macro "unfold_pipe " n:ident " at " hyp:locationHyp : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe
    (`LinuxUser.Syscalls.Pipe ++ n.getId))) at $hyp:locationHyp)

/-! ## The resume trace, with the pipe table of the retry's kernel -/

/-- `resume_trace_full`, also carrying the pipe table through stack growth. -/
theorem resume_trace_pipes {k : KernelData} {tid : Tid} {answers cpu result}
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (waits : ∀ task entry wait, k.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : Syscalls.run k answers (Syscalls.resume tid) cpu = .ok result) :
    ∃ g m task entry wait, Quiet m result.kernel ∧ k.task? tid = some task ∧
      task.phase = .blocked entry wait ∧ Resume.RetryTrace g m tid task entry wait ∧
      Contracts.Attempt.SameTables k g ∧ g.pipes = k.pipes := by
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  rw [kernel]
  unfold Syscalls.resume at body
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ OnlyVsockSockets g ∧
      Contracts.Attempt.SameTables k g ∧ g.pipes = k.pipes)
    (Q := fun u => ∃ g m task entry wait, Quiet m u ∧ k.task? tid = some task ∧
      task.phase = .blocked entry wait ∧ Resume.RetryTrace g m tid task entry wait ∧
      Contracts.Attempt.SameTables k g ∧ g.pipes = k.pipes) _ _ ⟨.refl k, sockets, .refl _, rfl⟩ body
  · intro g id start count permissions kind held
    refine ⟨held.1.trans (Quiet.grow g id start count permissions kind), ?_,
      held.2.2.1.trans (Contracts.Attempt.sameTables_grow ..), ?_⟩
    · unfold StackGrowth.grow
      split <;> exact held.2.1
    · have same := held.2.2.2
      unfold StackGrowth.grow
      split <;> exact same
  · intro c last value held ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := Transfers.run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_, mid, stepRan, tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by
      simp only [KernelData.task?, held.1.tasks]
    obtain ⟨task, entry, wait, found, phase, _, _, trace⟩ :=
      Resume.resumeStep_trace ((Handled.of_quiet held.1).ready ready) held.2.1
        (fun t e w hit => waits t e w (lookup ▸ hit)) stepRan
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, last, sweep, fin⟩ := run_bind_ok tail
      cases fin
      exact ⟨_, _, _, _, _, Resume.Quiets.driver _ sweep, lookup ▸ found, phase, trace, held.2.2.1, held.2.2.2⟩
    · cases tail
      exact ⟨_, _, _, _, _, .refl _, lookup ▸ found, phase, trace, held.2.2.1, held.2.2.2⟩

/-! ## The bodies of a pipe read wait on a nonempty pipe -/

open Walk in
theorem quietFrom_loop {k : KernelData} {α β : Type} (items : List α) (init : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x b, QuietFrom k (f x b)) :
    QuietFrom k (forIn items init f) := by
  induction items generalizing init with
  | nil => exact QuietFrom.of_reads (Reads.ret init)
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine QuietFrom.seq (each x init) (fun step => ?_)
    cases step with
    | done b => exact QuietFrom.of_reads (Reads.ret b)
    | yield b => exact ih b

open Walk in
/-- The scatter of a read copies to user memory and touches no task. -/
theorem scatter_quiets (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Quiets (Files.scatterWithCount bs bytes count) := by
  apply QuietFrom.quiets
  intro k
  unfold Files.scatterWithCount writeUserBytesEnd
  repeat' first
    | (apply QuietFrom.set; exact Quiet.trans (by assumption) (Quiet.copy (by assumption)))
    | with_reducible refine quietFrom_loop _ _ _ (fun _ _ => ?_)
    | quiet_step

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem reads_count : Walk.Reads readCount := by
  unfold readCount; repeat' reads_step

private def afterRead (k : KernelData) (id : PipeId) (pipe : LinuxUser.Pipe) (used : Nat) : KernelData :=
  let after := pipe.consume used
  let stored := {k with pipes := k.pipes.insert id after}
  let woke := if pipe.isFull && decide (after.buffers.length < pipe.buffers.length)
    then stored.notifyPipeWriters id (Poll.writableMask.setWidth 32) else stored
  if !after.isEmpty then woke.notifyPipeReaders id (Poll.readableMask.setWidth 32) else woke

private theorem afterRead_current (k : KernelData) (id pipe used) :
    (afterRead k id pipe used).current = k.current := by
  unfold afterRead
  dsimp only
  split <;> split <;> rfl

/-- The retry of a pipe read on a nonempty pipe returns a nonzero value on the same selection. -/
theorem resume_read_value {c : Context} {file opened id q bs n out last}
    (openedAt : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some q) (nonempty : q.isEmpty = false) (bound : n ≤ Files.maxRwCount)
    (ran : (Pipe.resumeRead file bs n).run c = .ok (out,last)) :
    ∃ v, out = .returns v ∧ v ≠ 0 ∧ last.kernel.current = c.kernel.current := by
  have grab := Extra.KernelStop.held_pipe_run openedAt target
  unfold Pipe.resumeRead at ran
  rw [StateT.run_bind, grab] at ran
  dsimp only [bind,Except.bind] at ran
  unfold_pipe readPass at ran
  have atPipe := Extra.KernelStop.pipe_lookup_run live
  rw [StateT.run_bind,atPipe,ok_bind] at ran
  simp only [nonempty,Bool.false_eq_true,ite_false,StateT.run_bind] at ran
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
    exact scatter_quiets bs (q.peek n) copied sc
  let used := q.consumedLength n copied
  let value := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
  let final := {mid with kernel := afterRead mid.kernel id q used}
  have actual : (out,last) = (.returns value,final) := by
    simp only [StateT.run,StateT.bind,bind,Except.bind] at ran
    unfold_pipe setPipe at ran
    unfold_pipe notifyWriters at ran
    unfold_pipe notifyReaders at ran
    cases full : (q.isFull && decide ((q.consume (q.consumedLength n copied)).buffers.length < q.buffers.length)) <;>
      cases emptyAfter : (q.consume (q.consumedLength n copied)).isEmpty <;>
      simp [modifyKernel,setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,pure,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,Except.bind,Except.pure,
        full,emptyAfter,final,value,used,afterRead,StateT.pure] at ran ⊢
    all_goals exact ⟨ran.1.symm,ran.2.symm⟩
  obtain ⟨returned,state⟩ := Prod.mk.inj actual
  subst out
  subst last
  exact ⟨value,rfl,pipe_value_ne_zero q n copied bound,
    (afterRead_current mid.kernel id q used).trans quiet.current⟩

/-- The interrupt body of a pipe read throws on a nonempty pipe. -/
theorem interrupt_read_fails {c : Context} {file opened id q out last}
    (openedAt : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some q) (nonempty : q.isEmpty = false)
    (ran : (Pipe.interruptRead file).run c = .ok (out,last)) : False := by
  have grab := Extra.KernelStop.held_pipe_run openedAt target
  unfold Pipe.interruptRead at ran
  rw [StateT.run_bind, grab] at ran
  dsimp only [bind,Except.bind] at ran
  have atPipe := Extra.KernelStop.pipe_lookup_run live
  rw [show ∀ {α β : Type} (x : SysM α) (f : α → SysM β), (StateT.bind x f).run c = (x >>= f).run c
    from fun _ _ => rfl] at ran
  rw [StateT.run_bind,atPipe] at ran
  dsimp only [bind,Except.bind] at ran
  simp [nonempty,StateT.run,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,throw,throwThe,
    MonadExceptOf.throw,StateT.lift,Except.bind,Except.pure,pure] at ran

/-! ## The resumed read -/

/-- A resume edge of PID 1's `read` on a nonempty pipe does not observe `0`, given that PID 1's
blocked read is not a pipe write (`noWrite`). -/
theorem resume_result_ne_zero {h} {s u : KernelState} {answers es} {c : Call} {file : OpenFile}
    {id : PipeId} {q : LinuxUser.Pipe} (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (noWrite : ∀ t e w, s.external.task? pid1 = some t → t.phase = .blocked e w →
      (Engine.syscallNumber e.context).toNat = 0 →
      (∀ f b n d, w ≠ .pipeWrite f b n d) ∧ (∀ f bs n d, w ≠ .pipeWritev f bs n d))
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some c) (number : c.nr = 0)
    (opened : (Edge.mk s (.resume pid1 answers) u es).callFile c = some file)
    (pipe : file.target = .pipe id) (found : s.external.pipe? id = some q) (nonempty : q.isEmpty = false)
    {t : Task} {entry : SyscallEntry} {wait : Wait} {r : Syscalls.Result}
    (source : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry wait)
    (nr : c.nr = (Engine.syscallNumber entry.context).toNat)
    (handler : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r)
    (kernel : u.external = r.kernel) : c.result ≠ some 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,value⟩ := Contracts.Attempt.call_resume (e := ⟨s,.resume pid1 answers,u,es⟩) rfl seen
  obtain ⟨_, facts⟩ := mi.procs
  have held : ∃ fd, wait.references.head? = some fd ∧ s.external.openFiles.openFiles.get? fd = some file := by
    simp only [Edge.callFile, source, Task.heldWait, blocked, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff] at opened
    exact opened
  obtain ⟨fd, head, fileAt⟩ := held
  have read0 : (Engine.syscallNumber entry.context).toNat = 0 := nr ▸ number
  have gate := facts.waits pid1 t entry wait source blocked
  obtain ⟨bs, n, kind⟩ : ∃ bs n, Extra.KernelStop.PipeReadWait fd wait bs n := by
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
  have args := (stop.blocked pid1 t entry wait source blocked (.inl rfl)).1
  have bound : n ≤ Files.maxRwCount := by cases kind <;> simpa only [Nat.zero_add] using args.1
  obtain ⟨g, m, task, entry', wait', post, found', phase', trace, same, pipes⟩ :=
    resume_trace_pipes (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets
      (fun t e w => facts.waits pid1 t e w) handler
  cases Option.some.inj (source.symm.trans found')
  cases blocked.symm.trans phase'
  obtain @⟨body,cx,mid,out,committed,es',chosen,start,ran,recorded,released⟩ := trace
  have cur : cx.kernel.current = some pid1 := by rw [start]; rfl
  have fileC : cx.kernel.openFiles.openFiles.get? fd = some file := by
    have files : cx.kernel.openFiles = s.external.openFiles := by rw [start]; exact same.openFiles
    rw [files]
    exact fileAt
  have live : cx.kernel.pipe? id = some q := by
    have rows : cx.kernel.pipes = s.external.pipes := by rw [start]; exact pipes
    simpa only [KernelData.pipe?, rows] using found
  obtain ⟨v, outEq, nz, curMid⟩ : ∃ v, out = .returns v ∧ v ≠ 0 ∧ mid.kernel.current = some pid1 := by
    cases kind with
    | scalar b n =>
      cases chosen with
      | interrupt eq =>
        cases eq
        exact (interrupt_read_fails fileC pipe live nonempty ran).elim
      | retry eq =>
        cases eq
        obtain ⟨v,o,z,cc⟩ := resume_read_value fileC pipe live nonempty bound ran
        exact ⟨v,o,z,cc.trans cur⟩
      | signal eq => cases eq
    | vector bs n =>
      cases chosen with
      | interrupt eq =>
        cases eq
        exact (interrupt_read_fails fileC pipe live nonempty ran).elim
      | retry eq =>
        cases eq
        obtain ⟨v,o,z,cc⟩ := resume_read_value fileC pipe live nonempty bound ran
        exact ⟨v,o,z,cc.trans cur⟩
      | signal eq => cases eq
  subst outEq
  cases recorded with
  | returns tid task0 _ sel _ =>
    cases Option.some.inj (curMid.symm.trans sel)
    have rows := Extra.KernelStop.tasks_after_release released
    have atU : u.external.task? pid1 = some (Resume.returnedTask task0 entry wait v) := by
      rw [kernel]
      change r.kernel.tasks.get? pid1 = _
      rw [post.tasks, rows]
      change ((mid.kernel.setTask pid1 _).task? pid1) = _
      simp [task?_setTask]
    have result : c.result = none ∨ c.result = some v.toInt := by
      rw [value]
      cases code : Errno.restartCode? v with
      | some x => left; simp [Contracts.Attempt.callValue, atU, Resume.returnedTask, code]
      | none => right; simp [Contracts.Attempt.callValue, atU, Resume.returnedTask, code,
          Contracts.Attempt.complete_rax]
    rcases result with none | val
    · rw [none]; simp
    · rw [val]
      intro same
      apply nz
      apply BitVec.toInt_inj.mp
      simpa using Option.some.inj same

end ProvableZdr.Gate.Proof.Sub.KfChild
