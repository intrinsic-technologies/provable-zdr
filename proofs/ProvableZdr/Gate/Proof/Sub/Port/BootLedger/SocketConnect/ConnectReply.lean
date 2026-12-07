import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectBytes
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketReply
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Proof.ProcFrames

/-! # Boot ledger: the reply to PID 1's pending `connect` -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
set_option linter.unusedSimpArgs false
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket

/-- A body whose first run does not ask for a stack growth runs once. -/
theorem growing_first {α : Type} {body : SysM α} {ctx last : Context} {v : α}
    (ran : (growingStacks body).run ctx = .ok (v, last))
    (ng : ∀ e, body.run { ctx with failedGrowths := some [] } = .error e → NotGrew e) :
    ∃ last', body.run { ctx with failedGrowths := some [] } = .ok (v, last') ∧
      last = { last' with failedGrowths := ctx.failedGrowths } := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  conv at ran => lhs; whnf
  split at ran
  · rename_i heq
    exact absurd rfl (ng _ heq _ _ _ _)
  · rename_i v' after heq
    cases ran
    exact ⟨after, heq, rfl⟩
  · cases ran

theorem blocked_complete {p : Machine.Platform} {s u : KernelState} {r : Syscalls.Result} {es}
    (out : r.outcome = .blocked) (done : Engine.completeSyscall p s pid1 r = .next u es) :
    es = r.events ∧ (u.external = { r.kernel with current := none } ∨
      u.external = { Rseq.scheduleRefreshFor r.kernel pid1 with current := none }) := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at done
  split at done <;> try contradiction
  split at done
  · cases done; exact ⟨rfl, .inl rfl⟩
  · split at done <;> try contradiction
    split at done <;> try contradiction
    cases done; exact ⟨rfl, .inr rfl⟩

/-- What the blocked completion keeps. -/
theorem blocked_view {k u : KernelData}
    (hu : u = { k with current := none } ∨ u = { Rseq.scheduleRefreshFor k pid1 with current := none }) :
    u.fileTables = k.fileTables ∧ u.openFiles = k.openFiles ∧ u.sockets = k.sockets ∧
      u.drivers.nsmRequests = k.drivers.nsmRequests ∧ (∀ t, t ≠ pid1 → u.task? t = k.task? t) ∧
      ∀ t, k.task? pid1 = some t → u.task? pid1 = some t ∨ u.task? pid1 = some (Rseq.scheduleRefresh t) := by
  rcases hu with rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun t h => .inl h⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun t ne => ?_, fun t h => .inr ?_⟩
    · change (Rseq.scheduleRefreshFor k pid1).task? t = _
      unfold Rseq.scheduleRefreshFor
      rw [task?_modifyTask]; simp [Ne.symm ne]
    · change (Rseq.scheduleRefreshFor k pid1).task? pid1 = _
      unfold Rseq.scheduleRefreshFor
      rw [task?_modifyTask]; simp [h]

theorem sockaddr_space {s : KernelState} {t : Task} {a port : Nat}
    (row : s.external.task? pid1 = some t) (part : SockaddrPart s a port 16) :
    ∃ sp, s.external.space? t.space = some sp := by
  have g := part 0 (by decide)
  rw [List.getElem?_eq_getElem (by rw [sockaddrBytes_length]; decide)] at g
  unfold Control.gateByte at g
  simp only [row, bind, Option.bind] at g
  cases hs : s.external.space? t.space with
  | none => simp [hs] at g
  | some sp => exact ⟨sp, rfl⟩

theorem fds_eq {s u : KernelState} {t t' : Task} (row : s.external.task? pid1 = some t)
    (row' : u.external.task? pid1 = some t') (ft : t'.fileTable = t.fileTable)
    (tables : u.external.fileTables = s.external.fileTables)
    (files : u.external.openFiles = s.external.openFiles) (n : Nat) :
    descriptorFile? u pid1 n = descriptorFile? s pid1 n := by
  simp only [descriptorFile?, row, row', KernelData.fileTable?, tables, files]
  simp [ft]

/-- A quiet return of `v` from a run that kept the task table and the descriptor tables. -/
theorem returned {s u : KernelState} {r : Syscalls.Result} {es} {v : BitVec 64} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (row : s.external.task? pid1 = some call.task) (phase : call.task.phase = .syscall call.entry)
    (out : r.outcome = .returns v) (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (tasks : r.kernel.tasks = s.external.tasks) (current : r.kernel.current = s.external.current)
    (tables : r.kernel.fileTables = s.external.fileTables) (files : r.kernel.openFiles = s.external.openFiles)
    (nsm : r.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    u.external.task? pid1 = some {call.task with phase := .user} ∧ u.external.current = some pid1 ∧
      Machine.ThreadContext.capture u = call.entry.complete v ∧
      (∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t) ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (∀ n, descriptorFile? u pid1 n = descriptorFile? s pid1 n) ∧ es = r.events := by
  have rowR : r.kernel.task? pid1 = some call.task := by
    simpa only [KernelData.task?, tasks] using row
  obtain ⟨parent, saved, rfl, evs⟩ := quiet_return out
    (fun t got => mi.pid1.pid1Quiet.not_pending (by simpa only [KernelData.task?, tasks] using got))
    (fun t got => (mi.pid1.settled t (by simpa only [KernelData.task?, tasks] using got)).notify)
    done_
  obtain ⟨_, prow, pphase⟩ := pendingSyscall_lookup parent
  have ptask : parent.task = call.task := Option.some.inj (prow.symm.trans rowR)
  have pentry : parent.entry = call.entry := by
    have e : Task.Phase.syscall parent.entry = .syscall call.entry :=
      pphase.symm.trans ((congrArg Task.phase ptask).trans phase)
    injection e
  have found : (Engine.resumeSyscall {s with external := r.kernel} parent
      (parent.entry.complete v)).external.task? pid1 = some {call.task with phase := .user} := by
    simp [Engine.resumeSyscall, task?_setTask, ptask]
  refine ⟨found, ?_, ?_, ?_, ?_, ?_, evs⟩
  · show r.kernel.current = _
    rw [current, cur]
  · rw [pentry]; exact capture_installUser (call.entry.complete v) {s with external := r.kernel}
  · intro t ne
    simp [Engine.resumeSyscall, task?_setTask, Ne.symm ne]
    simp only [KernelData.task?, tasks]
  · exact nsm
  · exact fds_eq row found rfl tables files

/-- A blocked completion of a run that parked PID 1 on `w` in a kernel that kept the task table
otherwise and the descriptor tables. -/
theorem blocked_done {s u : KernelState} {r : Syscalls.Result} {es} {K : KernelData} {w : Wait}
    (call : KernelData.PendingSyscall s.external pid1)
    (row : s.external.task? pid1 = some call.task)
    (out : r.outcome = .blocked) (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (kern : r.kernel = K.setTask pid1 {call.task with phase := .blocked call.entry w})
    (tasks : K.tasks = s.external.tasks)
    (tables : K.fileTables = s.external.fileTables) (files : K.openFiles = s.external.openFiles)
    (nsm : K.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    ∃ t', u.external.task? pid1 = some t' ∧ t'.phase = .blocked call.entry w ∧
      (∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t) ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (∀ n, descriptorFile? u pid1 n = descriptorFile? s pid1 n) ∧ es = r.events ∧
      u.external.sockets = K.sockets := by
  obtain ⟨evs, hu⟩ := blocked_complete out done_
  obtain ⟨ft, of, so, ns, oth, me⟩ := blocked_view hu
  have rowR : r.kernel.task? pid1 = some {call.task with phase := .blocked call.entry w} := by
    rw [kern, task?_setTask]; simp
  have tabR : r.kernel.fileTables = s.external.fileTables := by rw [kern]; exact tables
  have fileR : r.kernel.openFiles = s.external.openFiles := by rw [kern]; exact files
  rcases me _ rowR with got | got
  · refine ⟨_, got, rfl, fun t ne => ?_, ?_, fds_eq row got rfl (ft.trans tabR) (of.trans fileR), evs, ?_⟩
    · rw [oth t ne, kern, task?_setTask, if_neg (Ne.symm ne)]
      simp only [KernelData.task?, tasks]
    · rw [ns, kern]; exact nsm
    · rw [so, kern]; rfl
  · refine ⟨_, got, rfl, fun t ne => ?_, ?_, fds_eq row got rfl (ft.trans tabR) (of.trans fileR), evs, ?_⟩
    · rw [oth t ne, kern, task?_setTask, if_neg (Ne.symm ne)]
      simp only [KernelData.task?, tasks]
    · rw [ns, kern]; exact nsm
    · rw [so, kern]; rfl

/-- What the reply to PID 1's pending `connect` leaves. -/
inductive ConnectReplied (s u : KernelState) (es : List Event) (entry : SyscallEntry) (task : Task)
    (fd id port : Nat) : Prop
  | returns (v : BitVec 64) (msb : v.msb = true)
      (found : u.external.task? pid1 = some {task with phase := .user})
      (current : u.external.current = some pid1)
      (context : Machine.ThreadContext.capture u = entry.complete v)
      (others : ∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t)
      (nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
      (fds : ∀ n, descriptorFile? u pid1 n = descriptorFile? s pid1 n)
      (out : es.filterMap installed.vsock.output = [] ∨
        es.filterMap installed.vsock.output = [.connect id 3 port false])
  | blocked (t' : Task) (w : Wait)
      (found : u.external.task? pid1 = some t') (phase : t'.phase = .blocked entry w)
      (others : ∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t)
      (nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
      (fds : ∀ n, descriptorFile? u pid1 n = descriptorFile? s pid1 n)
      (out : (es.filterMap installed.vsock.output = [] ∧ u.external.sockets = s.external.sockets ∧
          ¬ FreshSocket s.external id) ∨
        (es.filterMap installed.vsock.output = [.connect id 3 port false] ∧
          ∀ f, descriptorFile? u pid1 fd = some f → ∀ sock, u.external.socketForTarget? f.target = some sock →
            ∃ peer : LinuxUser.Socket.VsockAddress, sock.vsockState? = some (.connecting peer) ∧
              peer.cid.toNat = 3 ∧ peer.port.toNat = port))

private theorem connect_reply_walk {s u : KernelState} {es answers} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 42)
    {fd id port : Nat} (sockFd : SockFd s fd id)
    (rdi : (call.entry.context.get .rdi).toNat = fd) (rdx : (call.entry.context.get .rdx).toNat = 16)
    (part : SockaddrPart s (call.entry.context.get .rsi).toNat port 16) (portOk : port = 9000 ∨ port = 5000)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ConnectReplied s u es call.entry call.task fd id port ∧
      (es = [] ∨ ∃ peer, es = [.socketOutput id (.vsockConnect peer)]) := by
  obtain ⟨_, row, phase⟩ := pendingSyscall_lookup call
  have quietT : call.task.signalPending = false := mi.pid1.pid1Quiet.not_pending row
  obtain ⟨r, ran, done_⟩ := reply_run mi call cur pend step
  rw [nr] at ran
  have route : catalog.lookup 42 = some (fun raw => growingStacks (Connect.execute
      (Connect.Arguments.decode raw))) := rfl
  obtain ⟨last, body, events, tasks, kvm⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  obtain ⟨sp, spT⟩ := sockaddr_space row part
  have mapped := sockaddr_mapped row spT part
  have small : fd < 8 := by
    refine Nat.lt_of_not_le fun big => ?_
    have none := mi.fds.1.2.2.2.2.2.2.2.2 fd big
    simp [SockFd, none] at sockFd
  have len : (Connect.Arguments.decode (Engine.syscallArguments call.entry.context)).length = 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Connect.Arguments.decode, Engine.syscallArguments, BitVec.toNat_setWidth, rdx]
    rfl
  have fdEq : (Connect.Arguments.decode (Engine.syscallArguments call.entry.context)).fd.toNat = fd := by
    simp only [Connect.Arguments.decode, Engine.syscallArguments, BitVec.toNat_setWidth, rdi]
    omega
  let ctx0 : Context := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩
  have E := connect_exec_end (ctx := { ctx0 with failedGrowths := some [] })
    (args := Connect.Arguments.decode (Engine.syscallArguments call.entry.context))
    cur row phase quietT spT len mapped mi.sockets rfl
  obtain ⟨last', body1, lastEq⟩ := growing_first body E.1
  have ee := E.2 _ _ body1
  have nk : VM.NoKvm s.external := mi.pid1.noKvm
  have kL : last.kernel = last'.kernel := by rw [lastEq]
  have evL : last.events = last'.events := by rw [lastEq]
  generalize ho : r.outcome = o at ee
  cases ee with
  | early e c kernel evs =>
    have rk : r.kernel = s.external := by
      rw [kvm (by rw [kL, kernel]; exact nk), kL, kernel]; try rfl
    obtain ⟨found, current, context, others, nsm, fds, evR⟩ :=
      returned mi call cur row phase ho done_ (by rw [rk]) (by rw [rk]) (by rw [rk]) (by rw [rk]) (by rw [rk])
    have empty : es = [] := by rw [evR, events, evL, evs]
    refine ⟨.returns _ ?_ found current context others nsm fds (.inl (empty ▸ rfl)), .inl empty⟩
    · have big := errno_big e
      rw [BitVec.msb_eq_decide]; simp; omega
  | vsock fid opened id' bytes c0 desc target read k0 e0 fin =>
    have dF : descriptorFile? s pid1 fd = some opened := by
      obtain ⟨table, d, ht, hd, hid, hoF⟩ := desc
      dsimp only [ctx0] at ht
      simp only [KernelData.currentFileTable?, KernelData.currentTask?, cur, Option.bind_some, row] at ht
      rw [fdEq] at hd
      simp only [descriptorFile?, row, Option.bind_eq_bind, Option.bind_some]
      change (s.external.fileTable? call.task.fileTable).bind _ = _
      rw [ht]; simp only [Option.bind_some, hd, hid]; exact hoF
    have idEq : id' = id := by
      simp [SockFd, dF, installed, vsockAPI, target] at sockFd; exact sockFd
    subst idEq
    have bEq : bytes = sockaddrBytes port := sockaddr_read row spT part read
    subst bEq
    have dec0 := decode_port port portOk
    have p32 : (BitVec.ofNat 32 port).toNat = port := by
      rw [BitVec.toNat_ofNat]; rcases portOk with rfl | rfl <;> decide
    cases fin with
    | returns e c S sent kernel evs out =>
      have rk : r.kernel = s.external.withSockets S := by
        rw [kvm (by rw [kL, kernel, k0]; exact ⟨nk.files, nk.vms⟩), kL, kernel, k0]; try rfl
      obtain ⟨found, current, context, others, nsm, fds, evR⟩ :=
        returned mi call cur row phase ho done_ (by rw [rk]) (by rw [rk]) (by rw [rk]) (by rw [rk]) (by rw [rk])
      have esEq : es = sent := by rw [evR, events, evL, evs, e0]; rfl
      have emitted : es = [] ∨ ∃ peer, es = [.socketOutput id' (.vsockConnect peer)] := by
        rcases out with empty | ⟨peer, _, send⟩
        · exact .inl (esEq.trans empty)
        · exact .inr ⟨peer, esEq.trans send⟩
      refine ⟨.returns _ ?_ found current context others nsm fds ?_, emitted⟩
      · have big := errno_big e
        rw [BitVec.msb_eq_decide]; simp; omega
      · subst esEq
        rcases out with h0 | ⟨peer, dp, h1⟩
        · exact .inl (by rw [h0]; rfl)
        · rw [dec0] at dp; cases dp
          refine .inr ?_
          rw [h1]; simp [installed, vsockAPI, p32]
    | waits c kernel evs connecting =>
      have rk : r.kernel = parked s.external call.task call.entry fid := by
        rw [kvm (by rw [kL, kernel, k0]; exact ⟨nk.files, nk.vms⟩), kL, kernel, k0]; try rfl
      obtain ⟨t', found, tph, others, nsm, fds, evR, socks⟩ :=
        blocked_done (K := s.external) call row ho done_ rk rfl rfl rfl rfl
      have empty : es = [] := by rw [evR, events, evL, evs, e0]
      refine ⟨.blocked t' _ found tph others nsm fds (.inl ⟨empty ▸ rfl, socks, ?_⟩), .inl empty⟩
      · rintro ⟨old,lookup,proto⟩
        obtain ⟨sock,peer,got,conn⟩ := connecting
        rw [k0] at got
        obtain rfl := Option.some.inj (lookup.symm.trans got)
        rw [proto] at conn
        cases conn
    | sent peer c dp kernel evs =>
      rw [dec0] at dp; cases dp
      have rk : r.kernel = parked (s.external.withSockets (connecting s.external.sockets id'
          ⟨3, BitVec.ofNat 32 port, false⟩)) call.task call.entry fid := by
        rw [kvm (by rw [kL, kernel, k0]; exact ⟨nk.files, nk.vms⟩), kL, kernel, k0]; try rfl
      obtain ⟨t', found, tph, others, nsm, fds, evR, socks⟩ :=
        blocked_done call row ho done_ rk rfl rfl rfl rfl
      have packet : es = [.socketOutput id' (.vsockConnect ⟨3, BitVec.ofNat 32 port, false⟩)] := by
        rw [evR, events, evL, evs, e0]; rfl
      refine ⟨.blocked t' _ found tph others nsm fds (.inr ⟨?_, ?_⟩), .inr ⟨_, packet⟩⟩
      · rw [evR, events, evL, evs, e0]; simp [ctx0, installed, vsockAPI, p32]
      · intro f hf sock hs
        rw [fds, dF] at hf; cases hf
        rw [target] at hs
        simp only [KernelData.socketForTarget?, KernelData.socket?, SocketTable.socket?, socks,
          connecting, SocketTable.modify, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_modify_self] at hs
        obtain ⟨old, _, rfl⟩ := Option.map_eq_some_iff.mp hs
        exact ⟨_, rfl, rfl, p32⟩

theorem connect_reply {s u : KernelState} {es answers} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 42)
    {fd id port : Nat} (sockFd : SockFd s fd id)
    (rdi : (call.entry.context.get .rdi).toNat = fd) (rdx : (call.entry.context.get .rdx).toNat = 16)
    (part : SockaddrPart s (call.entry.context.get .rsi).toNat port 16) (portOk : port = 9000 ∨ port = 5000)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ConnectReplied s u es call.entry call.task fd id port :=
  (connect_reply_walk mi call cur pend nr sockFd rdi rdx part portOk step).1

/-- A boot connect reply emits only the connect packet, if it emits anything. -/
theorem connect_reply_event_shapes {s u : KernelState} {es answers} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 42)
    {fd id port : Nat} (sockFd : SockFd s fd id)
    (rdi : (call.entry.context.get .rdi).toNat = fd) (rdx : (call.entry.context.get .rdx).toNat = 16)
    (part : SockaddrPart s (call.entry.context.get .rsi).toNat port 16) (portOk : port = 9000 ∨ port = 5000)
    (step : Engine.step P s (.reply answers) = .next u es) :
    es = [] ∨ ∃ peer, es = [.socketOutput id (.vsockConnect peer)] :=
  (connect_reply_walk mi call cur pend nr sockFd rdi rdx part portOk step).2

end ProvableZdr.Gate.Proof.Boot.K2c
