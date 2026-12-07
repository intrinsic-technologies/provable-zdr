import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeSocket
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectFrames

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

theorem connectCompleted_of_values
    (values : ∀ {h s answers r v} (_src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1),
      execute s.external 42 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      r.outcome = .returns v → Errno.restartCode? v = none) : Completed 42 := by
  intro h s w tid answers r inv src call pending turn nr ran ready nonrestore check
  obtain rfl := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  obtain ⟨g, growth, frame, _, returned | blocked⟩ := ConnectOps.frames call inv src.machine src.extra.stop pending nr ran
  all_goals have selected : r.kernel.current = some pid1 :=
    (congrArg KernelData.current frame).trans (growth.quiet.current.trans call.selected)
  · obtain ⟨v, out, tasks⟩ := returned
    apply False.elim (check (parentReturn src call out (values src call ran out) selected ?_))
    simpa only [KernelData.task?, tasks, growth.quiet.tasks] using (pendingSyscall_lookup call).2.1
  · obtain ⟨out, w, row, _⟩ := blocked
    exact (check (blockedDescriptor out selected row (entry := call.entry) (wait := w) rfl)).elim

open Procs.Retry.Write Walk

private def OrdinaryOutcome : Outcome → Prop
  | .returns v => Errno.restartCode? v = none
  | _ => True

private theorem ordinaryBlock (w : Wait) : Produces (block w) OrdinaryOutcome := by
  intro c last out run
  rw [(Contracts.Attempt.block_run_frame run).1]
  trivial

private theorem producesTail {α : Type} {a : SysM α} {post : α → Prop} (h : Produces a post) :
    Produces (a >>= fun v => pure v) post := by
  intro c last out run
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok run
  cases tail; exact h first

/-- An error that `readErrorAnswerOrGap?` returns is on its list; the uncovered ones end at a gap. -/
private theorem orGapValue (es us : List Errno) (gap : String) :
    Produces (readErrorAnswerOrGap? es us gap) (fun v => ∀ e, v = some e → e ∈ es) := by
  unfold readErrorAnswerOrGap?
  with_reducible refine produces_bind (fun _ => ?_)
  repeat' first
    | with_reducible apply produces_throw
    | (with_reducible apply produces_ret; intro e same; cases same <;> exact List.contains_iff_mem.mp ‹_›)
    | with_reducible refine produces_bind (fun _ => ?_)
    | split

private theorem allowedErrorsOrGap {α : Type} {post : α → Prop} (allowed uncovered : List Errno) (gap : String)
    {tail : Option Errno → SysM α} (none_ : Produces (tail none) post)
    (some_ : ∀ e ∈ allowed, Produces (tail (some e)) post) :
    Produces (readErrorAnswerOrGap? allowed uncovered gap >>= tail) post := by
  intro c last out ran
  obtain ⟨v, mid, read, more⟩ := run_bind_ok ran
  cases v with
  | none => exact none_ more
  | some e => exact some_ e (orGapValue allowed uncovered gap read e rfl) more

/-- The request errnos (`ENOMEM`, and `ENODEV` while no other socket carries a connection) are
restart-free. -/
private theorem requestNormal {k : KernelData} {id e} (member : e ∈ Socket.Vsock.requestErrnos k id) :
    Errno.restartCode? e.result = none := by
  unfold Socket.Vsock.requestErrnos at member
  dsimp only at member
  split at member <;> exact normalMember (by decide) member

/-- The wait for a connection: a gap with a signal pending, else a block. -/
private theorem awaitOrdinary (file : OpenFileId) :
    Produces ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.awaitConnection) file)
      OrdinaryOutcome := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' first
    | with_reducible exact ordinaryBlock _
    | with_reducible apply produces_throw
    | with_reducible refine produces_bind (fun _ => ?_)
    | split

set_option maxHeartbeats 1500000 in
private theorem vsockConnectValue (file id sock st bytes nonblock)
    (failed : ∀ peer e, st = .failed peer e → e ∈ [Errno.ETIMEDOUT, .ECONNRESET, .EPROTO]) :
    Produces (Socket.Vsock.connect file id sock st bytes nonblock) OrdinaryOutcome := by
  unfold Socket.Vsock.connect
  cases st <;>
    simp only [Bool.false_eq_true, ite_false, pure_bind] <;>
    repeat' first
      | with_reducible exact awaitOrdinary _
      | with_reducible exact ordinaryBlock _
      | with_reducible exact producesTail (ordinaryBlock _)
      | with_reducible apply producesIte
      | (with_reducible apply produces_ret; change Errno.restartCode? _ = none; decide)
      | with_reducible apply produces_throw
      | with_reducible refine allowedErrorsOrGap _ _ _ ?_ (fun e member => ?_)
      | with_reducible refine allowedErrors _ ?_ (fun e member => ?_)
      | with_reducible refine produces_bind (fun _ => ?_)
      | dsimp only
      | split
  all_goals apply produces_ret
  all_goals change Errno.restartCode? _ = none
  all_goals first
    | decide
    | (apply normalMember _ (failed _ _ rfl); decide)
    | (apply normalMember _ (by assumption); decide)
    | exact requestNormal (by assumption)
    | (rename_i eq; cases eq; apply normalMember _ (by assumption); decide)
    | (rename_i member; split at member <;> apply normalMember _ member <;> decide)
    | contradiction

private theorem connectErrors {g : KernelData} {T : Outcome → KernelData → Prop}
    (es : List Errno) {tail : Option Errno → SysM Outcome}
    (pass : Execs.Outcomes (· = g) T (tail none))
    (error : ∀ e ∈ es, Execs.Outcomes (· = g) T (tail (some e))) :
    Execs.Outcomes (· = g) T (readErrorAnswer? es >>= tail) := by
  intro c last out before run
  obtain ⟨answer, mid, read, more⟩ := run_bind_ok run
  have kept := (Reads.errors es read).trans before
  rcases Contracts.Wire.error_answer_cases c es with ⟨_, _, eq⟩ | ⟨e, _, mem, _, eq⟩ | ⟨_, _, eq⟩
  · cases read.symm.trans eq; exact pass kept more
  · cases read.symm.trans eq; exact error e mem kept more
  · cases read.symm.trans eq

private theorem socketError {c mid : Context} {opened : OpenFile} {e : Errno}
    (ran : (Socket.socketFromFile opened).run c = .ok (.error e, mid)) : e = .ENOTSOCK := by
  unfold Socket.socketFromFile at ran
  split at ran
  · simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    split at ran <;> cases ran
  · cases ran
  · cases ran; rfl

private theorem socketFromFileCases {g : KernelData} (vsock : OnlyVsockSockets g)
    {opened : OpenFile} {tail : Except Errno (SocketId × LinuxUser.Socket) → SysM Outcome}
    (found : ∀ id sock st, g.socket? id = some sock → sock.protocolState = .vsock st →
      Execs.Outcomes (· = g) (fun out _ => OrdinaryOutcome out) (tail (.ok (id, sock))))
    (bad : Execs.Outcomes (· = g) (fun out _ => OrdinaryOutcome out) (tail (.error .ENOTSOCK))) :
    Execs.Outcomes (· = g) (fun out _ => OrdinaryOutcome out) (Socket.socketFromFile opened >>= tail) := by
  intro c last out before ran
  obtain ⟨v, mid, lookup, more⟩ := run_bind_ok ran
  obtain ⟨same, facts⟩ := ConnectOps.socket_run lookup
  have kept := same.trans before
  cases v with
  | error e => cases socketError lookup; exact bad kept more
  | ok pair =>
    obtain ⟨id, sock⟩ := pair
    have row := (facts _ _ rfl).2
    rw [before] at row
    obtain ⟨st, kind⟩ := vsock _ _ row
    exact found id sock st row kind kept more

private theorem ordinaryRet {g : KernelData} (v : BitVec 64) (normal : Errno.restartCode? v = none) :
    Execs.Outcomes (· = g) (fun out _ => OrdinaryOutcome out) (pure (.returns v)) := by
  intro c last out _ ran
  cases ran
  exact normal

set_option maxHeartbeats 1500000 in
private theorem connectValue {g : KernelData} (vsock : OnlyVsockSockets g) (errors : socketErrors g)
    (args : Socket.Connect.Arguments) :
    Execs.Outcomes (· = g) (fun out _ => OrdinaryOutcome out) (Socket.Connect.execute args) := by
  have finish {file id sock st bytes nb} (row : g.socket? id = some sock) (kind : sock.protocolState = .vsock st) :
      Execs.Outcomes (· = g) (fun out _ => OrdinaryOutcome out) (Socket.Vsock.connect file id sock st bytes nb) := by
    intro c last out _ ran
    apply vsockConnectValue _ _ _ _ _ _ _ ran
    intro peer e bad
    rw [errors id sock row peer e (by simp [LinuxUser.Socket.vsockState?, kind, bad])]
    decide
  unfold Socket.Connect.execute
  refine @ConnectOps.description_any g (fun out _ => OrdinaryOutcome out) args.fd _ (fun file opened row path => ?_) ?_
  all_goals
    repeat' (try dsimp only) <;> (try simp only [pure_bind, Bool.false_eq_true, ite_false]) <;> first
      | with_reducible exact finish (by assumption) (by assumption)
      -- `Connect.execute` passes the state as the projection of `protocolState` (one constructor)
      | with_reducible exact finish (by assumption) (by exact rfl)
      | with_reducible exact ConnectOps.Outs.tail (finish (by assumption) (by assumption))
      | with_reducible exact ordinaryRet _ (by decide)
      | with_reducible exact ordinaryRet _ (normalMember (es := Socket.policyErrors) (by decide) (by assumption))
      | with_reducible exact ordinaryRet _ (normalMember (es := [Errno.ENOMEM]) (by decide) (by assumption))
      | with_reducible apply Execs.Outcomes.stop
      | with_reducible apply Execs.Outcomes.stop_bind
      | rw [‹LinuxUser.Socket.protocolState _ = .vsock _›]
      | with_reducible refine socketFromFileCases vsock (fun id client st sockRow kind => ?_) ?_
      | with_reducible refine connectErrors _ ?_ (fun err member => ?_)
      | with_reducible refine Execs.Outcomes.reads_bind (ConnectOps.optional_reads _ _ _) (fun _ => ?_)
      | with_reducible refine Execs.Outcomes.reads_bind (Reads.readBytes _ _) (fun _ => ?_)
      | split

theorem connectCompleted : Completed 42 := by
  apply connectCompleted_of_values
  intro h s answers r v src call ran out
  have route : catalog.lookup 42 = some (fun raw => growingStacks (Socket.Connect.execute (.decode raw))) := rfl
  obtain ⟨last, body, _, _, _⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  have ordinary : OrdinaryOutcome r.outcome := by
    apply KernelFrame.stack_retries (Q := fun o _ => OrdinaryOutcome o) _ body
    intro c mid o growth inner
    have errors : socketErrors c.kernel := by
      intro id sock row
      rw [CopyGrowth.kernel_after_growth growth] at row
      exact src.extra.stop.sockets.2 id sock row
    exact connectValue (ConnectOps.vsock_after_growth growth src.machine.sockets) errors _ rfl inner
  rw [out] at ordinary
  exact ordinary

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
