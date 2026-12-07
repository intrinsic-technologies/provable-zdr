import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionOutputs
import ProvableZdr.Gate.Proof.Machine.Extra.TransferRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Contracts.Reply.ForkEvents
import ProvableZdr.Gate.Contracts.Reply.KillEvents
import ProvableZdr.Gate.Contracts.Reply.WaitEvents
import ProvableZdr.Gate.Contracts.Reply.DescriptorEvents

/-! # Session outputs: release paths, numbers and continuations

The obligations of `SessionOutputs.lean` with no existing reply-event lemma: `close` (3), `fork`
(57), `wait4` (61), `kill` (62), `pipe2` (293), the number census `ServingNumber` and the call-less
continuation `ContinuationQuiet`. A VSOCK close is emitted only by `setReleased`, for a socket
the release erased (`KernelData.releaseOutputs`, `LinuxLemmas.Close`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Every event is a VSOCK close of a socket that `u` no longer has. -/
def Gone (u : KernelData) (es : List Event) : Prop :=
  ∀ ev ∈ es, ∃ id, ev = .socketOutput id .vsockClose ∧ u.socket? id = none

section Close
open LinuxUserProofs.VM Syscalls Extra.KernelStop

/-- `KernelStop.close_release` with the released socket gone. -/
theorem close_release_gone {k : KernelData} {file opened} (free : NoKvm k)
    (files : usableFiles k) (_sockets : OnlyVsockSockets k)
    (_row : k.openFiles.openFiles.get? file = some opened) :
    ∃ u es, k.releaseOpenFileCheckedE file = .ok (u,es) ∧ u.current = k.current ∧
      u.tasks = k.tasks ∧ NoKvm u ∧ Gone u es := by
  have gap : k.pipeReleaseGap? file = none := by
    unfold KernelData.pipeReleaseGap?
    rw [transfer_unwatched files file]
    repeat' split
    all_goals first | rfl | contradiction | (simp at *; done) | simp_all
  have kept := KernelData.releaseOpenFile_kept free file
  refine ⟨k.releaseOpenFile file, KernelData.releaseOutputs k (k.releaseOpenFile file),
    by rw [KernelData.releaseOpenFileCheckedE_of_gap gap]; rfl, kept.current, kept.tasks, kept.noKvm, ?_⟩
  intro ev mem
  obtain ⟨id, rfl, absent, -⟩ := KernelData.mem_releaseOutputs mem
  refine ⟨id, rfl, ?_⟩
  have noRow : (k.releaseOpenFile file).sockets.sockets[id]? = none := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at absent
    cases h : (k.releaseOpenFile file).sockets.sockets[id]? with
    | none => rfl
    | some _ => rw [h] at absent; exact (absent rfl).elim
  show (k.releaseOpenFile file).sockets.sockets.get? id = none
  rw [Std.TreeMap.get?_eq_getElem?]
  exact noRow

open LinuxUser.Syscalls.Files in
/-- A completed `close` emits only VSOCK closes of sockets its result no longer has (the walk of
`KernelStop.close_packets`). -/
theorem close_gone {k : KernelData} {task} {raw : RawArguments} {answers : List Answer}
    {cpu : CpuInfo} {r : Result} (caller : k.currentTask? = some task) (free : NoKvm k)
    (files : usableFiles k) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) : Gone r.kernel r.events := by
  let body := Outcome.returns <$> Close.execute (Close.Arguments.decode raw)
  change runOutcome k answers (withDriverReleaseOnReturn body) cpu = .ok r at ran
  have refused {e : Stop} (h : body.run ⟨k,answers,[],none,cpu⟩ = .error e) : False := by
    rw [runOutcome_release_error k answers body e h] at ran
    cases ran
  have finish {u : KernelData} {v es rest} (cur : u.current = k.current) (tasks : u.tasks = k.tasks)
      (clean : NoKvm u) (gone : Gone u es)
      (run : body.run ⟨k,answers,[],none,cpu⟩ = .ok (.returns v, ⟨u,rest,es,none,cpu⟩)) :
      Gone r.kernel r.events := by
    have present : u.currentTask?.isSome = true := by
      have same : u.currentTask? = k.currentTask? := by
        unfold KernelData.currentTask? KernelData.task?
        rw [cur, tasks]
      simp [same, caller]
    have released := withDriverReleaseOnReturn_run_returns body _ _ v run clean.allKvmReferenced present
    simp only [StateT.run] at released
    cases rest with
    | nil =>
      have eq : runOutcome k answers (withDriverReleaseOnReturn body) cpu = .ok ⟨.returns v,u,es⟩ := by
        simp only [runOutcome, StateT.run]
        rw [released]
        rfl
      rw [eq] at ran
      cases ran
      exact gone
    | cons x xs =>
      have eq : runOutcome k answers (withDriverReleaseOnReturn body) cpu = .error (.input .extra) := by
        simp only [runOutcome, StateT.run]
        rw [released]
        rfl
      rw [eq] at ran
      cases ran
  cases htable : k.currentFileTable? with
  | none =>
    exact (refused (e := .invariant "the current task's descriptor table is missing") (by
      simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
        StateT.run_bind, StateT.run_get, pure_bind, htable]
      rfl)).elim
  | some table =>
  let fd := (raw.arg1.setWidth 32).toNat
  have bad (miss : (descriptorContext? k table fd).run ⟨k,answers,[],none,cpu⟩ =
      .ok (none, ⟨k,answers,[],none,cpu⟩)) := finish (v := Errno.EBADF.result)
        rfl rfl free (rest := answers) (es := []) (fun _ h => by cases h) (by
          dsimp only [fd] at miss
          simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
            StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, miss]
          rfl)
  cases slot : table.descriptors.get? fd with
  | none => exact bad (descriptorContext_run_none k table fd _ slot)
  | some entry =>
    cases opened : k.openFiles.openFiles.get? entry.openFileId with
    | none => exact bad (descriptorContext_run_dangling k table fd entry _ slot opened)
    | some file =>
      have hctx := descriptorContext_run k table fd entry file ⟨k,answers,[],none,cpu⟩ slot opened
      let closed := k.modifyFileTable task.fileTable (·.erase fd)
      have usable : usableFiles closed := files
      obtain ⟨u,es,release,cur,tasks,clean,gone⟩ := close_release_gone (k := closed)
        (file := entry.openFileId) ⟨free.files,free.vms⟩ usable (fun id sock h => sockets id sock h) opened
      have watch : closed.pipeReleaseGap? entry.openFileId = none :=
        (KernelData.releaseOpenFileCheckedE_ok release).1
      dsimp only [fd] at hctx
      dsimp only [closed, fd] at watch release
      cases answers with
      | nil =>
        exact (refused (e := .input .missing) (by
          simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
            StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
          simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
            StateT.get, caller, pure, StateT.pure, Except.pure, Except.bind, watch]
          rfl)).elim
      | cons a rest =>
        by_cases valid : a = .value 0
        · subst a
          apply finish (v := 0) (rest := rest) (es := es) cur tasks clean gone
          simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
            StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
          simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
            StateT.get, caller, pure, StateT.pure, Except.pure, Except.bind, watch]
          simp only [Close.Choice.read, readAnswer, Close.effectE, applyEffect, setKernel,
            bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
            MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind, Functor.map,
            liftM, monadLift, MonadLift.monadLift, StateT.lift, modify, modifyGet,
            MonadStateOf.modifyGet, StateT.modifyGet, release]
          rfl
        · exact (refused (e := .input .invalid) (by
            simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
              StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
            simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
              StateT.get, caller, pure, StateT.pure, Except.pure, Except.bind, watch]
            simp only [Close.Choice.read, readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get,
              StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind,
              Functor.map]
            cases a with
            | value n => cases n with
              | zero => exact (valid rfl).elim
              | succ n => rfl
            | _ => rfl)).elim

end Close

/-- A live session descriptor's socket is present. -/
theorem live_socket {ch : SessionFd} {s : KernelState} (live : ch.live installed s) :
    s.external.socket? ch.socket ≠ none := by
  obtain ⟨_, file, _, sid, peer⟩ := live
  intro absent
  cases tgt : file.target <;> simp [installed, vsockAPI, tgt] at sid
  subst sid
  simp [installed, vsockAPI, tgt, KernelData.socketForTarget?, absent] at peer

/-- An edge whose events are `Gone` from a kernel with the sockets of `u` keeps `Emits`. -/
theorem Emits.of_gone {k : KernelData} {u : KernelState} {es call} {ch : SessionFd}
    (gone : Gone k es) (sockets : u.external.sockets = k.sockets) (after : ch.live installed u) :
    Emits es call ch := by
  constructor
  · intro mem
    obtain ⟨ev, evMem, out⟩ := List.mem_filterMap.mp mem
    obtain ⟨id, rfl, absent⟩ := gone ev evMem
    simp [installed, vsockAPI] at out
    subst out
    exact live_socket after (by simpa only [KernelData.socket?, sockets] using absent)
  · intro id bs mem
    obtain ⟨ev, evMem, out⟩ := List.mem_filterMap.mp mem
    obtain ⟨id', rfl, _⟩ := gone ev evMem
    simp [installed, vsockAPI] at out

/-- `close(fd)` releases at most its description; a VSOCK close it emits names a socket the result
no longer has, while the session socket is still live after the edge. A blocked PID-1 wait is never
a `close` (`KernelStop.pid1_blocked_number`). -/
theorem close_outputs : CallOutputs 3 := by
  intro h s w d u es c ch edge which seen tid nr
  rcases which with ⟨answers, rfl, current⟩ | ⟨answers, rfl⟩
  · obtain ⟨ref, pending, num, args, _⟩ := Contracts.Attempt.call_reply rfl seen
    clear args
    revert ref pending num
    rw [tid]
    intro ref pending num
    obtain ⟨_, refFound, refPhase⟩ := pendingSyscall_lookup ref
    cases KernelFrame.reply edge.src.machine edge.step with
    | syscall call r pending' ran done_ _ _ ready noRestore _ _ _ _ _ _ _ _ _ _ _ _ after =>
      obtain ⟨selected, found, _⟩ := pendingSyscall_lookup call
      obtain rfl := Option.some.inj (selected.symm.trans current)
      obtain rfl := Option.some.inj (pending'.symm.trans pending)
      have n : Engine.syscallNumber call.entry.context = 3 :=
        BitVec.eq_of_toNat_eq (by rw [← num, nr]; rfl)
      rw [n] at ran
      have caller : s.external.currentTask? = some call.task := by
        simp [KernelData.currentTask?, selected, found]
      have gone := close_gone caller edge.src.machine.pid1.noKvm edge.src.extra.stop.files
        edge.src.machine.sockets ran
      rw [Extra.EngineReplay.completionEvents ready noRestore done_]
      exact Emits.of_gone gone after.files.sockets edge.after
    | exit r current' found phase =>
      obtain rfl := Option.some.inj (current'.symm.trans current)
      rw [refFound] at found
      cases found
      rw [refPhase] at phase
      cases phase
    | start current' found phase =>
      obtain rfl := Option.some.inj (current'.symm.trans current)
      rw [refFound] at found
      cases found
      rw [refPhase] at phase
      cases phase
  · obtain ⟨_, t, entry, wait, found, blocked, num, _⟩ := Contracts.Attempt.call_resume rfl seen
    have allowed := List.mem_map_of_mem (f := BitVec.toNat)
      (edge.src.extra.stop.pid1_blocked_number found blocked)
    change (Engine.syscallNumber entry.context).toNat ∈ ([0,1,20,34,42,61,230] : List Nat) at allowed
    rw [← num, nr] at allowed
    exact ((by decide : 3 ∉ ([0,1,20,34,42,61,230] : List Nat)) allowed).elim

/-- A PID-1 reply completing `c`: the handler's dispatch and its completion. -/
theorem reply_dispatch {h s w answers u es c} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (tid : c.tid = pid1) :
    ∃ (call : KernelData.PendingSyscall s.external pid1) (r : Syscalls.Result),
      (Engine.syscallNumber call.entry.context).toNat = c.nr ∧
      Syscalls.execute s.external (BitVec.ofNat 64 c.nr) (Engine.syscallArguments call.entry.context)
        answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s pid1 r = .next u es := by
  obtain ⟨ref, pending, num, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  clear args
  revert ref pending num
  rw [tid]
  intro ref pending num
  obtain ⟨r, ran, done_⟩ := launch_reply_dispatch inv pending step
  have op : BitVec.ofNat 64 c.nr = Engine.syscallNumber ref.entry.context := by simp [num]
  exact ⟨ref, r, num.symm, by rw [op]; exact ran, done_⟩

/-- A PID-1 call that never blocks (`KernelStop.pid1_blocked_number`) and whose reply emits
nothing. -/
theorem outputs_of_reply {n : Nat} (unblocked : n ∉ ([0,1,20,34,42,61,230] : List Nat))
    (quiet : ∀ {h s w answers u es} {r : Syscalls.Result}
      (call : KernelData.PendingSyscall s.external pid1), Invariant installed h s w → s.external.current = some pid1 →
      (Engine.syscallNumber call.entry.context).toNat = n →
      Syscalls.execute s.external (BitVec.ofNat 64 n) (Engine.syscallArguments call.entry.context)
        answers (Engine.cpuInfo P) = .ok r →
      Engine.completeSyscall P s pid1 r = .next u es → es = []) : CallOutputs n := by
  intro h s w d u es c ch edge which seen tid nr
  rcases which with ⟨answers, rfl, current⟩ | ⟨answers, rfl⟩
  · obtain ⟨call, r, num, ran, done_⟩ := reply_dispatch edge.inv edge.step seen tid
    rw [nr] at num ran
    exact .of_quiet (by rw [quiet call edge.inv current num ran done_]; rfl)
  · obtain ⟨_, t, entry, wait, found, blocked, num, _⟩ := Contracts.Attempt.call_resume rfl seen
    have allowed := List.mem_map_of_mem (f := BitVec.toNat)
      (edge.src.extra.stop.pid1_blocked_number found blocked)
    change (Engine.syscallNumber entry.context).toNat ∈ ([0,1,20,34,42,61,230] : List Nat) at allowed
    rw [← num, nr] at allowed
    exact (unblocked allowed).elim

/-- `fork` emits nothing (`Contracts.Reply.fork_reply_events`). -/
theorem fork_outputs : CallOutputs 57 :=
  outputs_of_reply (by decide) fun _ inv current _ ran done_ =>
    Contracts.Reply.fork_reply_events inv current ran done_

/-- `kill` emits nothing (`Contracts.Reply.kill_reply_events`). -/
theorem kill_outputs : CallOutputs 62 :=
  outputs_of_reply (by decide) fun call inv _ number ran done_ =>
    Contracts.Reply.kill_reply_events call inv number ran done_

/-- `pipe2` emits nothing (`Contracts.Reply.pipe_create_reply_events`). -/
theorem pipe2_outputs : CallOutputs 293 :=
  outputs_of_reply (by decide) fun _ inv _ _ ran done_ =>
    Contracts.Reply.pipe_create_reply_events inv ran done_

section WaitResume
open LinuxUser.Syscalls Contracts Contracts.Reply.HandlerEvents

/-! The events half of `Sub.HandlerWalks.child_retry_quiet` (`Sub/HandlerWalks/Resume.lean`,
`Sub/HandlerWalks/QuietResume.lean`), copied without the NSM log so that its module's closure is not
needed. -/

/-- Copy of `Sub.HandlerWalks.ReturnsOrBlocks`. -/
private def ReturnsOrBlocks (op : SysM Syscalls.Outcome) : Prop :=
  ∀ {ctx last : Context} {out}, op.run ctx = .ok (out,last) → Sink.ReturnedOrBlocked out

private theorem ReturnsOrBlocks.bind {α : Type} (before : SysM α) {tail : α → SysM Syscalls.Outcome}
    (keep : ∀ a, ReturnsOrBlocks (tail a)) : ReturnsOrBlocks (before >>= tail) := by
  intro ctx last out ran
  obtain ⟨a,mid,_,rest⟩ := Attempt.run_bind_ok ran
  exact keep a rest

private theorem ReturnsOrBlocks.block (w : Wait) : ReturnsOrBlocks (Syscalls.block w) := by
  intro ctx last out ran
  exact .inr (Attempt.block_run_frame ran).1

private theorem ReturnsOrBlocks.ret (v : BitVec 64) : ReturnsOrBlocks (pure (.returns v)) := by
  intro ctx last out ran
  cases ran
  exact .inl ⟨v,rfl⟩

private theorem ReturnsOrBlocks.stop (err : Stop) : ReturnsOrBlocks (throw err) := by
  intro ctx last out ran
  cases ran

private theorem ReturnsOrBlocks.stopBind {α : Type} (err : Stop) (f : α → SysM Syscalls.Outcome) :
    ReturnsOrBlocks (throw err >>= f) := by
  rintro ctx last out ⟨⟩

local macro "outcome_step" : tactic => `(tactic| first
  | with_reducible apply ReturnsOrBlocks.ret
  | with_reducible apply ReturnsOrBlocks.stopBind
  | with_reducible apply ReturnsOrBlocks.stop
  | with_reducible apply ReturnsOrBlocks.block
  | with_reducible refine ReturnsOrBlocks.bind _ (fun _ => ?_)
  | dsimp only
  | split)

/-- Copy of `Sub.HandlerWalks.wait_resume_shape`. -/
private theorem wait_resume_shape (target : WaitTarget) (addr usage : BitVec 64) {ctx mid : Context} {out}
    (ran : (Wait4.resume target addr usage).run ctx = .ok (out,mid)) : Sink.ReturnedOrBlocked out := by
  suffices h : ReturnsOrBlocks (Wait4.resume target addr usage) from h ran
  unfold Wait4.resume
  rw [Attempt.doWait_def]
  repeat' outcome_step

/-- Copy of `Sub.HandlerWalks.RegularTrace`. -/
private inductive RegularTrace (op : SysM Syscalls.Outcome) (wait : Wait) (t : Task) (entry : SyscallEntry)
    (initial last : Context) : Prop
  | mk {start mid : Context} {out : Syscalls.Outcome} {committed : KernelData} {events} :
    start.kernel = Resume.started initial.kernel pid1 t entry → start.events = initial.events →
    op.run start = .ok (out,mid) → Resume.Recorded wait entry mid.kernel out committed →
    (let k := {committed with current := Resume.restoredSelection initial.kernel committed out}
     k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld)) = .ok (last.kernel,events) →
    last.events = mid.events ++ events → RegularTrace op wait t entry initial last

/-- The end of a resume step: the wait's descriptions are released from the restored selection
and the released sockets' outputs appended. -/
private theorem finish_events {ctx last : Context} {selected : Option Tid} {wait : Wait} {v : BitVec 64}
    (ran : (do
      match (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
          (fun (current : KernelData) file => current.releaseOpenFileChecked file)
          ({ctx.kernel with current := selected} : KernelData) with
      | .ok released => setReleased released
      | .error reason => throw (Stop.gap reason)
      pure (0 : BitVec 64)).run ctx = .ok (v,last)) :
    ∃ es, (let k := {ctx.kernel with current := selected}
      k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld)) = .ok (last.kernel,es) ∧
      last.events = ctx.events ++ es := by
  cases fold : (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
      (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      ({ctx.kernel with current := selected} : KernelData) with
  | error reason =>
    rw [fold] at ran
    dsimp only at ran
    first
      | (obtain ⟨_,_,bad,_⟩ := Attempt.run_bind_ok ran; cases bad)
      | cases ran
  | ok u =>
    rw [fold] at ran
    dsimp only at ran
    obtain ⟨_,_,emit,ret⟩ := Attempt.run_bind_ok ran
    cases ret
    rw [setReleased_run] at emit
    cases emit
    refine ⟨KernelData.releaseOutputs ctx.kernel u,?_,rfl⟩
    show KernelData.releaseOpenFilesChecked _ _ = _
    unfold KernelData.releaseOpenFilesChecked
    rw [fold]
    rfl

private theorem modify_task_events (f : Task → Task) : KeepsEvents (modifyCurrentTask f) := by
  unfold modifyCurrentTask modifyKernel getCurrent getCurrentTask
  repeat' handler_event_step

local macro "pass_guard " h:ident : term => `( (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
  ProvableZdr.Gate.Proof.Resume.run_else) $h )

local macro "guard_fails " h:ident : term => `( (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
  ProvableZdr.Gate.Proof.Resume.run_else_guard) $h )

set_option maxHeartbeats 1700000 in
/-- Copy of `Sub.HandlerWalks.regular_trace`. -/
private theorem regular_trace {ctx last : Context} {t entry wait op v}
    (found : ctx.kernel.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (away : ctx.kernel.current ≠ some pid1) (quiet : t.signalPending = false)
    (which : (waitOperations pid1 t entry wait).resume = .asCurrent op)
    (gate : GateWait wait)
    (shape : ∀ {c next : Context} {o}, op.run c = .ok (o,next) → Sink.ReturnedOrBlocked o)
    (ran : (resumeStep pid1).run ctx = .ok (v,last)) : RegularTrace op wait t entry ctx last := by
  unfold resumeStep at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  rw [found] at tail
  dsimp only at tail
  rw [phase] at tail
  dsimp only at tail
  rw [ite_eq_right (show ¬ (ctx.kernel.current == some pid1) = true from fun h => away (beq_iff_eq.mp h)),which] at tail
  dsimp only at tail
  obtain ⟨picked,c0,answer,tail⟩ := Attempt.run_bind_ok tail
  cases picked with
  | some other =>
    dsimp only at tail
    obtain ⟨_,_,first,tail⟩ := Attempt.run_bind_ok tail
    cases first
    dsimp only at tail
    exact absurd (by simp [quiet]) (guard_fails tail)
  | none =>
    have same : c0 = ctx := by
      split at answer
      · obtain ⟨g,m,rg,rest⟩ := Attempt.run_bind_ok answer
        cases g
        · cases Attempt.readIfNext_false_run rg
          simp only [Bool.not_false,ite_true] at rest
          exact (Attempt.pure_run rest).2
        · simp only [Bool.not_true,Bool.false_eq_true,ite_false] at rest
          cases (Attempt.pure_run rest).1
      · exact (Attempt.pure_run answer).2
    have pickedEvents : c0.events = ctx.events := by rw [same]
    dsimp only at tail
    obtain ⟨_,_,first,tail⟩ := Attempt.run_bind_ok tail
    cases first
    dsimp only at tail
    have tail := pass_guard tail
    obtain ⟨_,_,installed,tail⟩ := Attempt.run_bind_ok tail
    cases installed
    obtain ⟨out,mid,body,tail⟩ := Attempt.run_bind_ok tail
    rcases shape body with ⟨value,rfl⟩ | rfl
    · dsimp only at tail
      have tail := pass_guard tail
      obtain ⟨_,c6,modifyRan,tail⟩ := Attempt.run_bind_ok tail
      obtain ⟨tid,old,selected,found',kernel⟩ := Attempt.modifyCurrentTask_run modifyRan
      have events := modify_task_events _ modifyRan
      have tail := Transfers.run_get_bind tail
      obtain ⟨es,released,append⟩ := finish_events tail
      refine .mk (start := {c0 with kernel := Resume.started ctx.kernel pid1 t entry}) rfl pickedEvents body
        (.returns _ _ _ selected found') ?_ (events ▸ append)
      rw [kernel] at released
      exact released
    · dsimp only at tail
      obtain ⟨cur,c5,curRan,tail⟩ := Attempt.run_bind_ok tail
      obtain ⟨same,lookup⟩ := Attempt.getCurrentTask_run curRan
      rw [same] at tail
      cases saved : cur.phase <;> rw [saved] at tail <;> try contradiction
      case blocked en w =>
        dsimp only at tail
        have tail := pass_guard tail
        have tail := Transfers.run_get_bind tail
        obtain ⟨es,released,append⟩ := finish_events tail
        exact .mk (start := {c0 with kernel := Resume.started ctx.kernel pid1 t entry}) rfl pickedEvents body (.blocked _ _ _ lookup saved) released append
      all_goals first
        | (dsimp only at tail; cases tail; done)
        | (dsimp only at tail; obtain ⟨_,_,bad,_⟩ := Attempt.run_bind_ok tail; cases bad)

/-- Copy of `Sub.HandlerWalks.grown_body`. -/
private theorem grown_body {α : Type} {op : SysM α} {ctx last : Context} {v}
    {base : KernelData} (grew : KernelFrame.Grows base ctx.kernel) (run : (growingStacks op).run ctx = .ok (v,last)) :
    ∃ c final : Context, KernelFrame.Grows base c.kernel ∧ c.events = ctx.events ∧
      op.run c = .ok (v,final) ∧ last.events = final.events ∧ last.kernel = final.kernel := by
  unfold growingStacks at run
  dsimp only [StateT.run] at run
  generalize hf : ctx.answers.length + 1 = fuel at run
  generalize hk : ctx.kernel = k at run grew
  generalize ha : ctx.answers = answers at run
  clear hf hk ha
  induction fuel generalizing k answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at run => lhs; whnf
    split at run
    · dsimp only at run
      split at run
      · exact ih _ (grew.grow _ _ _ _ (by assumption)) _ run
      · contradiction
    · rename_i val next actual
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj run)
      exact ⟨⟨k,answers,ctx.events,some [],ctx.cpu⟩,next,grew,rfl,actual,rfl,rfl⟩
    · contradiction

/-- The events part of `Sub.HandlerWalks.resume_envelope`. -/
private theorem resume_envelope {k : KernelData} {answers cpu r}
    (run : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) :
    ∃ start mid v, KernelFrame.Grows k start.kernel ∧ start.events = [] ∧
      (resumeStep pid1).run start = .ok (v,mid) ∧ r.events = mid.events := by
  unfold Syscalls.run runOutcome at run
  simp only [StateT.run_map] at run
  cases done_ : (Syscalls.resume pid1).run ⟨k,answers,[],none,cpu⟩ with
  | error stop => simp [done_,Bind.bind,Except.bind,Functor.map,Except.map] at run
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    simp only [done_,Bind.bind,Except.bind,Functor.map,Except.map] at run
    split at run <;> try contradiction
    cases run
    obtain ⟨start,finished,grew,empty,wrapped,events,_⟩ := grown_body KernelFrame.Grows.refl done_
    rw [events]
    unfold withDriverReleaseOnCompletion at wrapped
    have tail := Transfers.run_get_bind wrapped
    dsimp only at tail
    split at tail
    rotate_left
    · contradiction
    obtain ⟨result,mid,actual,tail⟩ := Attempt.run_bind_ok tail
    have tail := Transfers.run_get_bind tail
    refine ⟨start,mid,result,grew,empty,actual,?_⟩
    split at tail
    · obtain ⟨⟨⟩,next,sweep,ret⟩ := Attempt.run_bind_ok tail
      cases ret
      exact Cleanup.OpenEvents.driver_events sweep
    · cases tail
      rfl

/-- The events half of `Sub.HandlerWalks.child_retry_quiet`: a child wait has no open file to release. -/
theorem child_retry_events {h s w answers u es t entry target addr usage}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry (.child target addr usage))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : es = [] := by
  obtain ⟨r,run,_⟩ := Attempt.resume_step_run step
  obtain ⟨_,events⟩ := Reply.accepted_resume run step
  obtain ⟨start,mid,v,grew,empty,took,ev⟩ := resume_envelope run
  have before := grew.quiet
  have row : start.kernel.task? pid1 = some t := by simpa only [KernelData.task?,before.tasks] using found
  have off := pid1_resume_off_cpu found phase step
  have trace := regular_trace row phase (before.current ▸ off) (inv.endpoint.pid1Quiet.not_pending found)
    (op := Wait4.resume target addr usage) rfl trivial (fun ran => wait_resume_shape _ _ _ ran) took
  obtain ⟨_,first,body,_,release,last⟩ := trace
  obtain ⟨_,releaseEvents⟩ := Prod.mk.inj (Except.ok.inj release)
  have output := Reply.wait_resume_events target addr usage body
  rw [events,ev,last,← releaseEvents,KernelData.releaseOutputs_self,List.append_nil,output,first,empty]

end WaitResume

/-- A PID-1 resume of a blocked `wait4` emits nothing: the blocked wait is a child wait
(`KernelStop.child_of_blocked_wait4`), which holds no description (`child_retry_events`). -/
theorem wait4_resume_quiet {h s w answers u es task entry wait} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry wait) (nr : (Engine.syscallNumber entry.context).toNat = 61)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    es.filterMap installed.vsock.output = [] := by
  obtain ⟨target, addr, usage, rfl⟩ := src.extra.stop.child_of_blocked_wait4 found blocked
    (BitVec.eq_of_toNat_eq (by rw [nr]; rfl))
  rw [child_retry_events inv found blocked step]
  rfl

/-- `wait4` emits nothing: its reply (`Contracts.Reply.wait_reply_events`) and its resume
(`wait4_resume_quiet`). -/
theorem wait4_outputs : CallOutputs 61 := by
  intro h s w d u es c ch edge which seen tid nr
  rcases which with ⟨answers, rfl, current⟩ | ⟨answers, rfl⟩
  · obtain ⟨call, r, num, ran, done_⟩ := reply_dispatch edge.inv edge.step seen tid
    rw [nr] at num ran
    exact .of_quiet (by rw [Contracts.Reply.wait_reply_events edge.inv ran done_]; rfl)
  · obtain ⟨_, t, entry, wait, found, blocked, num, _⟩ := Contracts.Attempt.call_resume rfl seen
    exact .of_quiet (wait4_resume_quiet edge.inv edge.src found blocked (num ▸ nr) edge.step)

/-- A PID-1 reply without an observed call is impossible: PID 1 is settled
(`Pid1SettledPhase`: never `exiting` or `starting`), and a pending call is observed. -/
theorem continuation_quiet : ContinuationQuiet := by
  intro h s w a u es ch edge current seen
  have settled := edge.src.machine.pid1.settled
  cases KernelFrame.reply edge.src.machine edge.step with
  | syscall call r pending =>
    obtain ⟨selected, _, _⟩ := pendingSyscall_lookup call
    simp [Edge.call, selected, pending] at seen
  | exit r current' found phase =>
    obtain rfl := Option.some.inj (current'.symm.trans current)
    have good := (settled _ found).phase
    rw [phase] at good
    exact good.elim
  | start current' found phase =>
    obtain rfl := Option.some.inj (current'.symm.trans current)
    have good := (settled _ found).phase
    rw [phase] at good
    exact good.elim

/-- Some serving span (`sessionRow`'s live spans and anchors) has the PC. -/
private def onServingSpan (pc : Nat) : Bool :=
  (sessionRow.live ++ sessionRow.anchors).any fun p => decide (p.lo ≤ pc) && decide (pc ≤ p.hi)

set_option maxRecDepth 100000 in
/-- Every measured PID-1 row is a serving number, or its issuing PC is reached and on no serving
span (`socket` at `0x4001da`, `connect` at `0x4001f3`). -/
private theorem rows_serving : ∀ r ∈ Coverage.syscallRows,
    r.2 ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat) →
    r.2 ∈ servingNumbers ∨ (ReleasePC.reached r.1 = true ∧ onServingSpan r.1 = false) := by
  decide +kernel

/-- After the boot ingress PID 1 completes only `servingNumbers` calls. The call completes the
entry its task carried (`Sub.MTruncate.pid1_record_entry`), whose issuing PC has a measured row
(`Sub.MTruncate.entry_row`); the issuing context is on a serving span (`ServingEdge.onRow`), and the
`socket`/`connect` rows' PCs are on none. -/
theorem serving_number : ServingNumber := by
  intro h s w d u es c ch edge seen tid
  obtain ⟨task, entry, found, carry, nr, _, _⟩ := Sub.MTruncate.pid1_record_entry seen tid
  obtain ⟨pc, _, ret, row, regs⟩ := Sub.MTruncate.entry_row edge.src.machine found carry
  rw [nr]
  rcases rows_serving _ row regs.allowed with serving | ⟨reached, off⟩
  · exact serving
  · have rip : (Pid1Prov.savedIssueContext entry).RIP = pc := by
      show BitVec.sub entry.returnPoint.rip 2 = pc
      rw [ret]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨p, mem, lo, hi, _⟩ :=
      edge.onRow (Pid1Prov.savedIssueContext entry) (.inr ⟨task, entry, found, carry, rfl⟩)
        (by rw [rip]; exact reached)
    rw [rip] at lo hi
    have on : onServingSpan pc.toNat = true :=
      List.any_eq_true.mpr ⟨p, mem, by simp [lo, hi]⟩
    rw [on] at off
    cases off

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
