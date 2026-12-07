import ProvableZdr.Gate.Proof.Machine.Extra.ConnectOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectSocketChange
import ProvableZdr.Gate.Proof.Machine.ProcessConnect

/-! `ConnectReplyFrames`: through stack growth, PID 1's connect changes only the socket of its
description (a `ConnectSocketChange`, never to a new failure, never out of `.connected`) and, when
it blocks, the caller's phase. A connect that edits the socket or blocks has passed the overlap
test, so no task held the description's connect wait (`ConnectSocketChange.stop`). -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ConnectOps
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private abbrev setVsock' := (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState)

/-! ### Dispatch with no KVM object -/

/-- With no KVM object after the handler, the release sweep of a returning handler is the
identity: the reply is the handler's outcome and last kernel. -/
theorem dispatch_clean {k nr raw answers cpu r handler}
    (which : catalog.lookup nr = some handler)
    (clean : ∀ {out last}, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      VM.NoKvm last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok r) :
    ∃ last, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (r.outcome, last) ∧
      r.kernel = last.kernel := by
  unfold Syscalls.execute at done
  rw [which] at done
  obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok done
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, body, tail⟩ := run_bind_ok whole
  have noKvm := clean body
  dsimp only at tail
  split at tail
  · rename_i value
    obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok tail
    obtain ⟨same, _⟩ := run_getCurrentTask got
    subst same
    obtain ⟨_, c2, sweep, final⟩ := run_bind_ok rest1
    change Kvm.releaseUnheld caller.space _ = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ noKvm.allKvmReferenced] at sweep
    obtain ⟨_, same⟩ := Prod.mk.inj (Except.ok.inj sweep)
    subst same
    obtain ⟨outcome, same⟩ := Prod.mk.inj (Except.ok.inj final)
    subst same
    rw [← outcome]
    exact ⟨_, body, kernel⟩
  · obtain ⟨outcome, same⟩ := Prod.mk.inj (Except.ok.inj tail)
    subst same
    rw [← outcome]
    exact ⟨_, body, kernel⟩

/-! ### The overlap test -/

/-- A connect run either returns with its context unchanged or has passed the overlap test: no
task holds the connect wait of its description. -/
theorem connect_quiet_or_free {c last : Context} {file id sock state bytes nb out}
    (ran : (Socket.Vsock.connect file id sock state bytes nb).run c = .ok (out, last)) :
    (∃ v, out = .returns v ∧ last = c) ∨ ∀ tid, ¬ VsockConnect.Holds c.kernel tid file := by
  by_cases busy : c.kernel.tasks.toList.any
      (fun row => row.2.heldWait == some (.socket (.vsock (.connect file)))) = true
  · left
    by_cases shut : (sock.shutdown.read || sock.shutdown.write) = true <;>
      cases state <;>
      simp [Socket.Vsock.connect, shut, get, getThe, MonadStateOf.get, StateT.get, bind,
        StateT.bind, pure, StateT.pure, StateT.run, Except.bind, Except.pure, busy] at ran
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := ran; exact ⟨_, rfl, rfl⟩)
      | (split at ran <;>
          (try simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran) <;> first
          | contradiction
          | (obtain ⟨rfl, rfl⟩ := ran; exact ⟨_, rfl, rfl⟩))
      | skip
  · right
    rintro tid ⟨t, row, held⟩
    exact busy (List.any_eq_true.mpr ⟨(tid, t), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,
      by simp [held]⟩)

/-! ### The walk of `Vsock.connect` -/

/-- Only the sockets changed, by a connect edit of socket `id` (originally `a`) whose current
protocol state is `st`. -/
def Cur (g : KernelData) (id : SocketId) (a : LinuxUser.Socket) (st : LinuxUser.Socket.VsockState)
    (k : KernelData) : Prop :=
  k = {g with sockets := k.sockets} ∧
    ∃ b, k.socket? id = some b ∧ b.protocolState = .vsock st ∧ ConnectSocketChange g.sockets k.sockets id a b

/-- What `Vsock.connect` leaves: a connect edit of socket `id`, and a return with the rows
unchanged or the caller blocked. -/
def VFinal (g : KernelData) (id : SocketId) (a : LinuxUser.Socket) (out : Outcome) (k : KernelData) : Prop :=
  k = {g with sockets := k.sockets, tasks := k.tasks} ∧
    (∃ b, ConnectSocketChange g.sockets k.sockets id a b) ∧
    ((∃ v, out = .returns v ∧ k.tasks = g.tasks) ∨
     (out = .blocked ∧ ∃ tid t e w, g.current = some tid ∧ g.task? tid = some t ∧ t.phase = .syscall e ∧
        k.tasks = (g.setTask tid {t with phase := .blocked e w}).tasks))

theorem cur_start {g : KernelData} {id a st} (row : g.socket? id = some a)
    (protocol : a.protocolState = .vsock st) : Cur g id a st g :=
  ⟨rfl, a, row, protocol, .refl row⟩

theorem cur_set {g : KernelData} {id a st st'} {k : KernelData}
    (notConn : ∀ p q, st = .connected p q → False) (notFailed : ∀ p e, st' = .failed p e → False)
    (pre : Cur g id a st k) :
    Cur g id a st' (k.modifySocket id ({ · with protocolState := .vsock st' })) := by
  obtain ⟨shape, b, row, protocol, edit⟩ := pre
  obtain ⟨sk, hsk⟩ : ∃ sk, k.sockets = sk := ⟨_, rfl⟩
  rw [hsk] at shape
  subst shape
  refine ⟨rfl, {b with protocolState := .vsock st'}, ?_, rfl, ?_⟩
  · have inTable : sk.socket? id = some b := row
    change (sk.modify id _).socket? id = _
    simp only [SocketTable.socket?, SocketTable.modify, Std.TreeMap.get?_eq_getElem?] at inTable ⊢
    simp [inTable]
  · refine edit.modify _ ?_ ?_
    · intro peer err h
      simp only [LinuxUser.Socket.vsockState?] at h
      cases h
      exact (notFailed peer err rfl).elim
    · intro h
      simp only [LinuxUser.Socket.vsockState?, protocol] at h
      cases st <;> simp at h
      exact (notConn _ _ rfl).elim

theorem cur_set_step {g : KernelData} {id a st st'} (notConn : ∀ p q, st = .connected p q → False)
    (notFailed : ∀ p e, st' = .failed p e → False) {c mid : Context} {x : Unit} (pre : Cur g id a st c.kernel)
    (ran : (setVsock' id st').run c = .ok (x, mid)) : Cur g id a st' mid.kernel := by
  cases ran
  exact cur_set notConn notFailed pre

theorem vfinal_returns {g : KernelData} {id a st} {k : KernelData} (pre : Cur g id a st k) (v) :
    VFinal g id a (.returns v) k := by
  obtain ⟨shape, b, _, _, edit⟩ := pre
  obtain ⟨sk, hsk⟩ : ∃ sk, k.sockets = sk := ⟨_, rfl⟩
  rw [hsk] at shape edit
  subst shape
  exact ⟨rfl, ⟨b, edit⟩, .inl ⟨v, rfl, rfl⟩⟩

theorem vfinal_blocked {g : KernelData} {id a st w} {k : KernelData} {tid t e} (pre : Cur g id a st k)
    (current : k.current = some tid) (row : k.task? tid = some t) (phase : t.phase = .syscall e) :
    VFinal g id a .blocked (k.setTask tid {t with phase := .blocked e w}) := by
  obtain ⟨shape, b, _, _, edit⟩ := pre
  obtain ⟨sk, hsk⟩ : ∃ sk, k.sockets = sk := ⟨_, rfl⟩
  rw [hsk] at shape edit
  subst shape
  exact ⟨rfl, ⟨b, edit⟩, .inr ⟨rfl, tid, t, e, w, current, row, phase, rfl⟩⟩

theorem ret_cur {g : KernelData} {id a st} (v) :
    Execs.Outcomes (Cur g id a st) (VFinal g id a) (pure (.returns v)) := by
  apply Execs.Outcomes.ret
  intro k pre
  exact vfinal_returns pre v

namespace Outs

theorem step {S S' T : _} {α} {act : SysM α} {tail : α → SysM Outcome}
    (frame : ∀ {c mid : Context} {x}, S c.kernel → act.run c = .ok (x, mid) → S' mid.kernel)
    (rest : ∀ x, Execs.Outcomes S' T (tail x)) : Execs.Outcomes S T (act >>= tail) := by
  intro c last out pre ran
  obtain ⟨x, mid, first, second⟩ := run_bind_ok ran
  exact rest x (frame pre first) second

theorem tail {S T} {op : SysM Outcome} (one : Execs.Outcomes S T op) :
    Execs.Outcomes S T (op >>= fun v => pure v) := by
  intro c last out pre ran
  obtain ⟨_, _, left, right⟩ := run_bind_ok ran
  cases right
  exact one pre left

theorem block {S T} (w : Wait)
    (fits : ∀ k tid t e, S k → k.current = some tid → k.task? tid = some t → t.phase = .syscall e →
      T .blocked (k.setTask tid {t with phase := .blocked e w})) : Execs.Outcomes S T (Syscalls.block w) := by
  intro c last out pre ran
  obtain ⟨rfl, tid, t, e, current, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact fits _ tid t e pre current found phase

end Outs

theorem block_cur {g : KernelData} {id a st} (w : Wait) :
    Execs.Outcomes (Cur g id a st) (VFinal g id a) (Syscalls.block w) := by
  apply Outs.block
  intro k tid t e pre current row phase
  exact vfinal_blocked pre current row phase

set_option maxHeartbeats 2000000 in
theorem vsock_walk {g file id a st bytes nb} :
    Execs.Outcomes (Cur g id a st) (VFinal g id a) (Socket.Vsock.connect file id a st bytes nb) := by
  unfold Socket.Vsock.connect
  -- lean-x86: the wait is the private `awaitConnection`, and a request reads
  -- `readErrorAnswerOrGap?` (as in ConnectOperands' `vsock_connect`).
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  cases st <;>
  repeat' (try dsimp only) <;> (try simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind]) <;> first
    | with_reducible exact ret_cur _
    | with_reducible apply Execs.Outcomes.stop
    | with_reducible apply Execs.Outcomes.stop_bind
    | with_reducible exact Outs.tail (block_cur _)
    | with_reducible exact block_cur _
    | with_reducible refine Outs.step (fun pre ran => cur_set_step (by intro _ _ h; cases h)
        (by intro _ _ h; cases h) pre ran) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (emit_reads _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (orGap_reads _ _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind Walk.Reads.getState (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind Walk.Reads.task (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (Walk.Reads.errors _) (fun _ => ?_)
    | split

/-- No task of `g` holds the connect wait of `file`. -/
def Released (g : KernelData) (file : OpenFileId) : Prop :=
  ∀ tid t, g.task? tid = some t → t.heldWait ≠ some (.socket (.vsock (.connect file)))

/-- What a connect run leaves from `g`: the sockets unchanged, or a connect edit of the socket of
a description no task waits to connect; a return with the rows unchanged, or the caller
blocked. -/
def Final (g : KernelData) (out : Outcome) (k : KernelData) : Prop :=
  k = {g with sockets := k.sockets, tasks := k.tasks} ∧
    (k.sockets = g.sockets ∨ ∃ file opened id a b, g.openFiles.openFiles.get? file = some opened ∧
      opened.target = .socket id ∧ ConnectSocketChange g.sockets k.sockets id a b ∧ Released g file) ∧
    ((∃ v, out = .returns v ∧ k.tasks = g.tasks) ∨
     (out = .blocked ∧ ∃ tid t e w, g.current = some tid ∧ g.task? tid = some t ∧ t.phase = .syscall e ∧
        k.tasks = (g.setTask tid {t with phase := .blocked e w}).tasks))

theorem final_same {g : KernelData} (v) : Final g (.returns v) g :=
  ⟨rfl, .inl rfl, .inl ⟨v, rfl, rfl⟩⟩

theorem vsock_final {g : KernelData} {file opened id a st bytes nb}
    (fileAt : g.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id)
    (row : g.socket? id = some a) (protocol : a.protocolState = .vsock st) :
    Execs.Outcomes (· = g) (Final g) (Socket.Vsock.connect file id a st bytes nb) := by
  intro c last out pre ran
  subst pre
  rcases connect_quiet_or_free ran with ⟨v, rfl, rfl⟩ | free
  · exact final_same v
  · obtain ⟨shape, ⟨b, edit⟩, outcome⟩ := vsock_walk (cur_start row protocol) ran
    exact ⟨shape, .inr ⟨file, opened, id, a, b, fileAt, target, edit,
      fun tid t found held => free tid ⟨t, found, held⟩⟩, outcome⟩

/-! ### The walk of `Connect.execute` -/

theorem description_any {base : KernelData} {T : Outcome → KernelData → Prop} {fd : BitVec 32}
    {tail : Option (OpenFileId × OpenFile) → SysM Outcome}
    (found : ∀ file opened, base.openFiles.openFiles.get? file = some opened →
      opened.hasFlag LinuxUser.Syscalls.Files.OpenFlags.O_PATH = false →
      Execs.Outcomes (· = base) T (tail (some (file, opened))))
    (missing : Execs.Outcomes (· = base) T (tail none)) :
    Execs.Outcomes (· = base) T (LinuxUser.Syscalls.Files.openDescription? fd >>= tail) := by
  intro c last out pre ran
  obtain ⟨v, mid, first, second⟩ := run_bind_ok ran
  obtain ⟨same, facts⟩ := description_run first
  have pre' : mid.kernel = base := same.trans pre
  cases v with
  | none => exact missing pre' second
  | some pair =>
    obtain ⟨file, opened⟩ := pair
    obtain ⟨row, path⟩ := facts file opened rfl
    rw [pre] at row
    exact found file opened row path pre' second

theorem socket_any {base : KernelData} {T : Outcome → KernelData → Prop} (vsock : OnlyVsockSockets base)
    {opened : OpenFile} {tail : Except Errno (SocketId × LinuxUser.Socket) → SysM Outcome}
    (found : ∀ id client st, opened.target = .socket id → base.socket? id = some client →
      client.protocolState = .vsock st → Execs.Outcomes (· = base) T (tail (.ok (id, client))))
    (bad : ∀ e, Execs.Outcomes (· = base) T (tail (.error e))) :
    Execs.Outcomes (· = base) T (Socket.socketFromFile opened >>= tail) := by
  intro c last out pre ran
  obtain ⟨v, mid, first, second⟩ := run_bind_ok ran
  obtain ⟨same, facts⟩ := socket_run first
  have pre' : mid.kernel = base := same.trans pre
  cases v with
  | error e => exact bad e pre' second
  | ok pair =>
    obtain ⟨id, client⟩ := pair
    obtain ⟨target, row⟩ := facts id client rfl
    rw [pre] at row
    obtain ⟨st, kind⟩ := vsock id client row
    exact found id client st target row kind pre' second

theorem ret_base {g : KernelData} (v) : Execs.Outcomes (· = g) (Final g) (pure (.returns v)) := by
  apply Execs.Outcomes.ret
  intro k (eq : k = g)
  subst eq
  exact final_same v

set_option maxHeartbeats 2000000 in
theorem execute_final {g : KernelData} (vsock : OnlyVsockSockets g) (args : Socket.Connect.Arguments) :
    Execs.Outcomes (· = g) (Final g) (Socket.Connect.execute args) := by
  unfold Socket.Connect.execute
  refine description_any (fun file opened fileRow path => ?_) ?_
  · repeat' (try dsimp only) <;> (try simp only [pure_bind, Bool.false_eq_true, ite_false, ite_true]) <;> first
      | with_reducible exact ret_base _
      | with_reducible apply Execs.Outcomes.stop
      | with_reducible apply Execs.Outcomes.stop_bind
      | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
      | with_reducible refine socket_any vsock (fun id client st target sockRow kind => ?_) (fun _ => ?_)
      | with_reducible refine Execs.Outcomes.reads_bind (Walk.Reads.errors _) (fun _ => ?_)
      | with_reducible refine Execs.Outcomes.reads_bind (optional_reads _ _ _) (fun _ => ?_)
      | with_reducible refine Execs.Outcomes.reads_bind (Walk.Reads.readBytes _ _) (fun _ => ?_)
      | split
    all_goals first
      | exact Outs.tail (vsock_final fileRow target sockRow kind)
      | exact vsock_final fileRow target sockRow kind
      -- lean-x86: `ProtocolState` has one constructor, so `Connect.execute` passes the
      -- state as the projection of `client.protocolState`; splitting `client` reduces it to `st`.
      | (obtain ⟨⟨_⟩, _, _⟩ := client
         cases kind
         first
           | exact Outs.tail (vsock_final fileRow target sockRow rfl)
           | exact vsock_final fileRow target sockRow rfl)
  · dsimp only
    exact ret_base _

/-! ### Through stack growth and dispatch -/

theorem vsock_after_growth {k u : KernelData} (growth : KernelFrame.Grows k u) (vsock : OnlyVsockSockets k) :
    OnlyVsockSockets u := by
  intro id sock row
  rw [CopyGrowth.kernel_after_growth growth] at row
  exact vsock id sock row

theorem handler_final {k : KernelData} (vsock : OnlyVsockSockets k) {raw answers cpu out last}
    (ran : (growingStacks (Socket.Connect.execute (Socket.Connect.Arguments.decode raw))).run
      { kernel := k, answers := answers, cpu := cpu } = .ok (out, last)) :
    ∃ grown, KernelFrame.Grows k grown ∧ Final grown out last.kernel :=
  KernelFrame.stack_retries (Q := fun out u => ∃ grown, KernelFrame.Grows k grown ∧ Final grown out u)
    (fun {c _ _} growth body => ⟨c.kernel, growth,
      execute_final (vsock_after_growth growth vsock) _ (rfl : c.kernel = c.kernel) body⟩) ran

theorem noKvm_of {k u : KernelData} (old : VM.NoKvm k) (files : u.openFiles = k.openFiles)
    (kvm : u.drivers.kvm = k.drivers.kvm) : VM.NoKvm u := by
  refine ⟨fun id f row => old.files id f ?_, ?_⟩
  · rw [← files]; exact row
  · rw [kvm]; exact old.vms

/-- `ConnectReplyFrames`, proved. -/
theorem frames : ConnectReplyFrames := by
  intro h s w answers r call inv mi stop pending number ran
  have which : catalog.lookup 42 = some (fun a =>
      growingStacks (Socket.Connect.execute (Socket.Connect.Arguments.decode a))) := rfl
  have tables {out last} (body : (growingStacks (Socket.Connect.execute (Socket.Connect.Arguments.decode
      (Engine.syscallArguments call.entry.context)))).run
      { kernel := s.external, answers := answers, cpu := Engine.cpuInfo P } = .ok (out, last)) :
      ∃ grown, KernelFrame.Grows s.external grown ∧ Final grown out last.kernel ∧
        last.kernel.openFiles = s.external.openFiles ∧ last.kernel.drivers.kvm = s.external.drivers.kvm := by
    obtain ⟨grown, growth, fin⟩ := handler_final mi.sockets body
    have g1 := congrArg KernelData.openFiles fin.1
    have g2 := congrArg (fun k : KernelData => k.drivers.kvm) fin.1
    have s1 := congrArg KernelData.openFiles (CopyGrowth.kernel_after_growth growth)
    have s2 := congrArg (fun k : KernelData => k.drivers.kvm) (CopyGrowth.kernel_after_growth growth)
    exact ⟨grown, growth, fin, g1.trans s1, g2.trans s2⟩
  obtain ⟨last, body, kernel⟩ := dispatch_clean which (fun body => by
    obtain ⟨_, _, _, files, kvm⟩ := tables body
    exact noKvm_of mi.pid1.noKvm files kvm) ran
  obtain ⟨grown, growth, ⟨shape, socks, outcome⟩, _, _⟩ := tables body
  rw [kernel]
  have grownFields := CopyGrowth.kernel_after_growth growth
  have gFiles := congrArg KernelData.openFiles grownFields
  have gPipes := congrArg KernelData.pipes grownFields
  have gSockets := congrArg KernelData.sockets grownFields
  have gTasks := congrArg KernelData.tasks grownFields
  have gCurrent := congrArg KernelData.current grownFields
  have lFiles := (congrArg KernelData.openFiles shape).trans gFiles
  have lPipes := (congrArg KernelData.pipes shape).trans gPipes
  refine ⟨grown, growth, ?_, ?_, ?_⟩
  · have time := congrArg KernelData.time shape
    rw [time]
    exact shape
  · rcases socks with same | ⟨file, opened, id, a, b, fileAt, target, edit, free⟩
    · have eq : withReturnFiles s last.kernel = s := by
        unfold withReturnFiles
        rw [lFiles, lPipes, same.trans gSockets]
      rw [eq]
      exact stop
    · have eq : withReturnFiles s last.kernel = {s with external.sockets := last.kernel.sockets} := by
        unfold withReturnFiles
        rw [lFiles, lPipes]
      rw [eq]
      refine ConnectSocketChange.stop stop mi.sockets (gSockets ▸ edit) (gFiles ▸ fileAt) target ?_
      intro tid t found
      exact free tid t (by simp only [KernelData.task?, gTasks]; exact found)
  · rcases outcome with ⟨v, returned, tasks⟩ | ⟨blocked, tid, t, e, wait, current, row, phase, tasks⟩
    · exact .inl ⟨v, returned, tasks⟩
    · refine .inr ⟨blocked, wait, ?_, ?_⟩
      · obtain ⟨cur, lookup, saved⟩ := pendingSyscall_lookup call
        have same : tid = pid1 := Option.some.inj (current.symm.trans (gCurrent.trans cur))
        subst same
        have eqt : t = call.task := Option.some.inj (row.symm.trans (by
          simp only [KernelData.task?, gTasks]; exact lookup))
        subst eqt
        have eqe : e = call.entry := by rw [saved] at phase; cases phase; rfl
        subst eqe
        have via : last.kernel.task? pid1 =
            (grown.setTask pid1 {call.task with phase := .blocked call.entry wait}).task? pid1 := by
          simp only [KernelData.task?, tasks]
        rw [via, LinuxUserProofs.task?_setTask]
        simp
      · intro id ne
        obtain ⟨cur, _, _⟩ := pendingSyscall_lookup call
        have same : tid = pid1 := Option.some.inj (current.symm.trans (gCurrent.trans cur))
        subst same
        have via : last.kernel.task? id = (grown.setTask pid1 {t with phase := .blocked e wait}).task? id := by
          simp only [KernelData.task?, tasks]
        rw [via, LinuxUserProofs.task?_setTask, if_neg (Ne.symm ne)]
        simp only [KernelData.task?, gTasks]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ConnectOps
