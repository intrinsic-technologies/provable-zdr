import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.Common
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteCarried
import ProvableZdr.Gate.Contracts.Boot.Prefix
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketScan
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorTransfers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.Contracts.Wire.ReadWaitDecision
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census.Prov
open LinuxUser.Syscalls KernelFrame
open LinuxUserProofs.EngineProjection (network_view EngineSocketView)

private def forkCallerOk : Nat × Flow → Bool
  | (pc, .call target _) => target != 0x400200 || pc == 0x4037a5
  | _ => true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem forkCallers : successors.all forkCallerOk = true := by decide +kernel

/-- A fork would have crossed the launch site before its pending call could complete. -/
private theorem onlyTask_at_boot {h s w} (inv : Invariant installed h s w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (site : siteAt h s = .boot) : VM.OnlyTask s pid1 := by
  have noFork : AttemptPriorForksFail h := by
    intro e mem c observed who number _ _
    obtain ⟨pre, tail, split⟩ := List.append_of_mem mem
    obtain ⟨v, archive⟩ := inv.prefix pre.length e (by simp [split])
    have prior : Invariant installed pre e.before v := by simpa [split] using archive
    have parts := past split
    rcases fork_observation_origin observed who number with
      ⟨_, _, ref, _, nr⟩ | ⟨_, _, _, _, _, found, blocked, nr⟩
    · obtain ⟨_, found, pending⟩ := pendingSyscall_lookup ref
      have issue := (K2d.saved_site parts.machine found (.inl pending)).1
      have pc : (Pid1Prov.savedIssueContext ref.entry).RIP.toNat = 0x400214 := by
        simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
          or_false, nr] at issue
        omega
      have earlier : ∀ {pre' x tail'}, pre = pre' ++ x :: tail' → Sub.Kept.Parts pre' x.before :=
        fun {pre' x tail'} eq => past (tail := tail' ++ e :: tail) (by simp [split, eq])
      have here : Sub.Kept.Here e.before (Pid1Prov.savedIssueContext ref.entry) :=
        .inr ⟨ref.task, ref.entry, found, .inl pending, rfl⟩
      have reached : ReleasePC.reached (Pid1Prov.savedIssueContext ref.entry).RIP.toNat = true := by
        rw [pc]
        decide +kernel
      have top := (Sub.Kept.fnTop_of_parts prior parts earlier).top _ here reached
      cases stack : callStack pre with
      | nil =>
        simp [stack, Sub.Kept.FnAt, Sub.Kept.rootFns, pc,
          show Sub.Kept.fnOf 0x400214 = 0x400200 by decide] at top
      | cons f rest =>
        have flow := Sub.Kept.top_frame_flow prior parts earlier here reached stack
        rw [pc, show Sub.Kept.fnOf 0x400214 = 0x400200 by decide] at flow
        have caller : Sub.Pid1Stack.callPC f = 0x4037a5 := by
          simpa [forkCallerOk] using List.all_eq_true.mp forkCallers _ flow
        obtain ⟨member, _, _, selected, _, _⟩ := callStack_origin (stack ▸ List.mem_cons_self)
        have called : enterSite f.edge.before = some .launch := by
          simp only [enterSite, selected.1, selected.2, show f.edge.before.RIP.toNat = _ from caller]
          decide +kernel
        have silent := ((siteAt_boot_iff h s).mp site).2 f.edge
          (split ▸ List.mem_append_left _ member)
        rw [silent] at called
        cases called
    · exact (parts.machine.pid1Ctx.blocked_number found blocked nr).elim
  have none := Extra.KernelStop.Pid1SocketFiles.noChild_before_fork noFork
  exact ProcessDomain.onlyTask (none ▸ inv.endpoint.refined.lifetime.domain)

/-- The heartbeat iterator is a scalar receive or send for the syscall's original buffer.
The open file is the one in the issuing descriptor slot. -/
def HeartbeatWaitShape (entry : SyscallEntry) (wait : Wait) (file : OpenFileId) : Prop :=
  let raw := Engine.syscallArguments entry.context
  ∃ flags, wait = .socket (.vsock
    (if Engine.syscallNumber entry.context = 0 then
      .receive (Socket.Stream.scalar file flags raw.arg2 (min raw.arg3.toNat Files.maxRwCount))
    else .send (Socket.Stream.scalar file flags raw.arg2 (min raw.arg3.toNat Files.maxRwCount))))

private abbrev waitFd (entry : SyscallEntry) : Nat :=
  ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat

/-- The initial reply has installed the heartbeat scalar wait from the slot's open file. -/
def HeartbeatWaitIssued (nr : BitVec 64) : Prop :=
  ∀ {h s w answers u es task entry wait file opened id}, Invariant installed h s w →
    Sub.Kept.Parts h s →
    Engine.syscallNumber entry.context = nr → (Engine.syscallArguments entry.context).arg3 = 1 →
    (∃ pending : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some pending ∧ pending.entry = entry) →
    descriptorId s pid1 (waitFd entry) = some file →
    s.external.openFiles.openFiles.get? file = some opened → opened.target = .socket id →
    Engine.step P s (.reply answers) = .next u es → u.external.task? pid1 = some task →
    task.phase = .blocked entry wait → HeartbeatWaitShape entry wait file

/-- A reblocking retry of the heartbeat transfer keeps the exact wait iterator. -/
def HeartbeatWaitReblocked (nr : BitVec 64) : Prop :=
  ∀ {h s w answers u es before after entry old wait file}, Invariant installed h s w →
    Sub.Kept.Parts h s → Engine.syscallNumber entry.context = nr →
    (Engine.syscallArguments entry.context).arg3 = 1 →
    s.external.task? pid1 = some before → before.phase = .blocked entry old →
    descriptorId s pid1 (waitFd entry) = some file → HeartbeatWaitShape entry old file →
    Engine.step P s (.resume pid1 answers) = .next u es → u.external.task? pid1 = some after →
    after.phase = .blocked entry wait → wait = old

private theorem slot_back {s u : KernelState} {t t' fd file}
    (found : s.external.task? pid1 = some t) (found' : u.external.task? pid1 = some t')
    (same : t'.fileTable = t.fileTable) (tables : u.external.fileTables = s.external.fileTables)
    (slot : descriptorId u pid1 fd = some file) : descriptorId s pid1 fd = some file := by
  simpa only [descriptorId, found', found, same, KernelData.fileTable?, tables,
    Option.bind_eq_bind, Option.bind_some] using slot

private theorem socket_file_back {k u : KernelData} (files : FilesKept k u) {file opened id}
    (lookup : u.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id) :
    ∃ before, k.openFiles.openFiles.get? file = some before ∧ before.target = .socket id := by
  obtain ⟨before, was, _, keep⟩ := files.opened _ _ lookup
  refine ⟨before, was, ?_⟩
  rcases keep with eq | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact eq.symm.trans target
  all_goals rw [target] at bad; cases bad

private theorem no_run_before_wait {s u : KernelState} {i es t entry wait}
    (mi : MachineInv s) (only : VM.OnlyTask s pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (found : u.external.task? pid1 = some t) (blocked : t.phase = .blocked entry wait) : False := by
  obtain ⟨before, got, phase⟩ := Coverage.WaitsKept.run mi step _ _ _ ⟨t, found, blocked⟩
  obtain ⟨_, facts⟩ := mi.procs
  cases current : s.external.current with
  | none => simp [Engine.step, current, facts.noNotification] at step
  | some tid =>
    cases execution : s.external.userExecution? tid with
    | none => simp [Engine.step, current, execution] at step
    | some ref =>
      have row := TaskAt.lookup ref.toTaskAt
      obtain rfl := only tid _ row
      obtain rfl := Option.some.inj (got.symm.trans row)
      simpa [phase, Task.Phase.isUser] using ref.user

private theorem no_schedule_before_wait {s u : KernelState} {tid es t entry wait}
    (mi : MachineInv s) (only : VM.OnlyTask s pid1)
    (step : Engine.step P s (.schedule tid) = .next u es)
    (found : u.external.task? pid1 = some t) (blocked : t.phase = .blocked entry wait) : False := by
  obtain ⟨before, got, phase⟩ := (ScheduleRows.schedule (ready_of_mi mi) step).waits _ _ _ ⟨t, found, blocked⟩
  obtain ⟨_, facts⟩ := mi.procs
  by_cases same : tid = pid1
  · subst tid
    obtain ⟨ref, selected, which⟩ := taskAt?_of_task? got
    obtain ⟨init, atInit, group, _, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (atInit.symm.trans got)
    obtain ⟨proc, atGroup, alive, _⟩ := mi.pid1.pid1Process.group
    have noExit : (s.external.process? before.process).bind (·.groupExit) = none := by
      rw [group, atGroup]
      exact alive
    by_cases current : s.external.current = some pid1
    · simp [Engine.step, Engine.schedule, selected, which, phase, current, Id.run, Pure.pure] at step
    · cases cur : s.external.current with
      | none => simp [Engine.step, Engine.schedule, selected, which, phase, cur,
          facts.noNotification, noExit, Id.run, Pure.pure] at step
      | some other =>
        have ne : other ≠ pid1 := fun eq => current (by rw [cur, eq])
        simp [Engine.step, Engine.schedule, selected, which, phase, cur, ne,
          noExit, Id.run, Pure.pure] at step
  · have absent : s.external.task? tid = none := by
      cases row : s.external.task? tid with
      | none => rfl
      | some task => exact (same (only tid task row)).elim
    have none' : s.external.taskAt? tid = none := by simp [KernelData.taskAt?, absent]
    cases cur : s.external.current <;> simp [Engine.step, Engine.schedule, cur,
      facts.noNotification, none', Id.run] at step

/-- Trace a blocked heartbeat transfer back to its first reply, preserving the descriptor ID
across retries and intervening network decisions. -/
theorem heartbeat_wait_origin {h s w nr} (inv : Invariant installed h s w)
    (archive : ∀ {pre e tail}, h = pre ++ e :: tail → Sub.Kept.Parts pre e.before)
    (number : nr = 0 ∨ nr = 1) (issued : HeartbeatWaitIssued nr)
    (reblocked : HeartbeatWaitReblocked nr)
    (site : siteAt h s = .boot) {task entry wait file opened id}
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (saved : Engine.syscallNumber entry.context = nr)
    (one : (Engine.syscallArguments entry.context).arg3 = 1)
    (slot : descriptorId s pid1 (waitFd entry) = some file)
    (lookup : s.external.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id) :
    HeartbeatWaitShape entry wait file := by
  induction inv.reached generalizing w task wait opened with
  | boot ok loaded =>
    obtain ⟨t, got, phase⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (found.symm.trans got)
    rw [phase] at blocked
    contradiction
  | @snoc pre a d u es reach step ih =>
    let e : Edge := ⟨a, d, u, es⟩
    obtain ⟨v, savedInv⟩ := inv.prefix pre.length e (by simp [e])
    have prior : Invariant installed pre a v := by simpa [e] using savedInv
    have parts : Sub.Kept.Parts pre a := archive (tail := []) rfl
    have past : ∀ {p x tail}, pre = p ++ x :: tail → Sub.Kept.Parts p x.before :=
      fun {p x tail} eq => archive (tail := tail ++ [e]) (by simp [e, eq])
    have source : siteAt pre a = .boot := (siteAt_boot_iff _ _).mpr
      ⟨((siteAt_boot_iff _ _).mp site).2 e (by simp [e]),
        fun x mem => ((siteAt_boot_iff _ _).mp site).2 x (List.mem_append_left _ mem)⟩
    have only := onlyTask_at_boot prior past source
    cases d with
    | run i => exact (no_run_before_wait parts.machine only step found blocked).elim
    | schedule t => exact (no_schedule_before_wait parts.machine only step found blocked).elim
    | network id ev =>
      have view := network_view step
      have got := (view_task view pid1).symm.trans found
      have tables : u.external.fileTables = a.external.fileTables :=
        congrArg (fun view : EngineSocketView => view.machine.external.fileTables) view
      exact ih prior past source got blocked (slot_back got found rfl tables slot)
        (network_socket_file view.symm target lookup) target
    | trigger _ _ => exact (Pid1Phase.trigger prior parts.machine step).elim
    | externalPipeEnd _ => external_pipe_end
    | reapExternal _ => exact (Pid1Phase.reapExternal prior parts.machine step).elim
    | reply answers =>
      cases KernelFrame.reply parts.machine step with
      | @syscall tid call r pend ran done allowed kept ready noRestore init common fork openRows ordinaryStorage
          devices metadata writerSettings stored timers exec exitGroup after =>
        obtain ⟨_, got, pending⟩ := pendingSyscall_lookup call
        obtain rfl := only tid _ got
        have ctx := Pid1Phase.reply prior parts.machine step
        obtain ⟨t, row, old⟩ := Contracts.Wire.carried_before_block ctx found blocked
        cases Option.some.inj (got.symm.trans row)
        have same := Carries.unique (.inl pending) old
        have io : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20] := by
          rw [same, saved]
          rcases number with rfl | rfl <;> decide
        have handlers := (common (by rw [same, saved]; rcases number with rfl | rfl <;> decide)).replied
        obtain ⟨mid, atMid, completed⟩ := after.child.tasks pid1 task found
        obtain ⟨initial, atInitial, _, fileTable, _⟩ := handlers.tasks pid1 mid atMid
        cases Option.some.inj (got.symm.trans atInitial)
        have tables := after.rows.tables.trans (descriptor_transfer parts.machine call io ran).tables
        have inSlot := slot_back got found (completed.2.1.trans fileTable) tables slot
        obtain ⟨f, atFile, socket⟩ := socket_file_back
          (handlers.files.trans after.child.files) lookup target
        exact issued prior parts saved one ⟨call, pend, same⟩ inSlot atFile socket step found blocked
      | @exit tid t work r current got phase =>
        obtain rfl := only tid _ got
        have settled := (parts.machine.pid1.settled _ got).phase
        rw [phase] at settled
        exact settled.elim
      | @start tid t ctx addr r current got phase =>
        obtain rfl := only tid _ got
        have settled := (parts.machine.pid1.settled _ got).phase
        rw [phase] at settled
        exact settled.elim
    | resume tid answers =>
      obtain ⟨t, savedEntry, priorWait, got, phase, _⟩ := Files.resumed_blocked_task step
      obtain rfl := only tid t got
      obtain ⟨old, row, carries⟩ :=
        Contracts.Wire.carried_before_block (Pid1Phase.resume prior parts.machine step) found blocked
      cases Option.some.inj (got.symm.trans row)
      have same := Carries.unique (.inr (.inl ⟨priorWait, phase⟩)) carries
      subst savedEntry
      have frame := KernelFrame.resume parts.machine step
      obtain ⟨_, _, caller, _, _, _, _, callerAt, _, history, _⟩ := frame.trace
      cases Option.some.inj (got.symm.trans callerAt)
      have inSlot := slot_back got found (history.self _ found).2.1 frame.passive.tables slot
      obtain ⟨f, atFile, socket⟩ := socket_file_back frame.files lookup target
      have shape := ih prior past source got phase inSlot atFile socket
      rw [reblocked prior parts saved one got phase inSlot shape step found blocked]
      exact shape

/-- At the carried heartbeat call, the blocked iterator names the socket slot in its row. -/
theorem Carried.heartbeat_wait_at {h s w d u es task entry wait nr id}
    (k : Carried h s w d u es task entry) (number : nr = 0 ∨ nr = 1)
    (issued : HeartbeatWaitIssued nr) (reblocked : HeartbeatWaitReblocked nr)
    (blocked : task.phase = .blocked entry wait) (saved : Engine.syscallNumber entry.context = nr)
    (one : (Engine.syscallArguments entry.context).arg3 = 1)
    (fd : waitFd entry = reg (Pid1Prov.savedIssueContext entry) .rbx)
    (sock : SockFd s (reg (Pid1Prov.savedIssueContext entry) .rbx) id) :
    ∃ file, HeartbeatWaitShape entry wait file ∧
      descriptorId s pid1 (reg (Pid1Prov.savedIssueContext entry) .rbx) = some file := by
  obtain ⟨opened, observed, target⟩ := K2d.sockFd_target sock
  obtain ⟨table, desc, tableAt, descAt, lookup⟩ := K2d.descriptorFile_parts k.found observed
  have slot : descriptorId s pid1 (reg (Pid1Prov.savedIssueContext entry) .rbx) = some desc.openFileId := by
    simp only [descriptorId, k.found, tableAt, descAt, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  exact ⟨desc.openFileId, heartbeat_wait_origin k.inv k.past number issued reblocked k.site k.found
    blocked saved one (fd.symm ▸ slot) lookup target, slot⟩

/-- The iterator has the exact shape consumed by `K2d.resume_write_of_wait`. -/
theorem Carried.heartbeat_send_wait {h s w d u es task entry wait}
    (k : Carried h s w d u es task entry) (chain : callers h = [0x40057f, 0x400ab7, 0x40000a])
    (blocked : task.phase = .blocked entry wait)
    (issued : HeartbeatWaitIssued 1) (reblocked : HeartbeatWaitReblocked 1) :
    ∃ it : SocketTransfer, wait = .socket (.vsock (.send it)) ∧
      descriptorId s pid1 (reg (Pid1Prov.savedIssueContext entry) .rbx) = some it.file ∧
      it.buffers = [⟨0x40714e, 1⟩] ∧ it.remaining = 1 ∧ it.completed = 0 := by
  have chainMem : callers h ∈ socketChains := by simp [chain, socketChains]
  have row := (saved_rows k.st chainMem k.found).2 wait blocked
  rw [chain] at row
  obtain ⟨lo, hi, pre, _⟩ := row
  obtain ⟨sites, args, _, _⟩ := K2d.saved_site k.parts.machine k.found k.carries
  have measured : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x40016e ∧
      (Engine.syscallNumber entry.context).toNat = 1 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at sites
    omega
  obtain ⟨rdi, rsi, rdx, _, id, _, sock, _⟩ := pre (by omega)
  obtain ⟨opened, got, _⟩ := K2d.sockFd_target sock
  have small : reg (Pid1Prov.savedIssueContext entry) .rbx < 8 := by
    refine Nat.lt_of_not_le fun large => ?_
    have none := k.parts.machine.fds.1.2.2.2.2.2.2.2.2 _ large
    rw [none] at got
    cases got
  have nr : Engine.syscallNumber entry.context = 1 := BitVec.eq_of_toNat_eq measured.2
  have fd : waitFd entry = reg (Pid1Prov.savedIssueContext entry) .rbx := by
    simp only [waitFd, args, BitVec.toNat_setWidth]
    change reg (Pid1Prov.savedIssueContext entry) .rdi % 2^32 = _
    rw [rdi, Nat.mod_eq_of_lt (by omega)]
  have buf : (Engine.syscallArguments entry.context).arg2 = 0x40714e := by
    rw [args]
    exact BitVec.eq_of_toNat_eq rsi
  have one : (Engine.syscallArguments entry.context).arg3 = 1 := by
    rw [args]
    exact BitVec.eq_of_toNat_eq rdx
  obtain ⟨file, ⟨flags, shape⟩, slot⟩ := k.heartbeat_wait_at (.inr rfl) issued reblocked blocked nr one fd sock
  simp only [nr, show (1 : BitVec 64) ≠ 0 by decide, ↓reduceIte, buf, one] at shape
  exact ⟨_, shape, slot, rfl, rfl, rfl⟩

/-- The receive retry has the original scalar buffer and length, and the socket row's open file. -/
theorem Carried.heartbeat_receive_wait {h s w d u es task entry wait}
    (k : Carried h s w d u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (blocked : task.phase = .blocked entry wait)
    (issued : HeartbeatWaitIssued 0) (reblocked : HeartbeatWaitReblocked 0) :
    ∃ file flags, wait = .socket (.vsock (.receive (Socket.Stream.scalar file flags
      (Engine.syscallArguments entry.context).arg2 1))) ∧
      descriptorId s pid1 (reg (Pid1Prov.savedIssueContext entry) .rbx) = some file := by
  have chainMem : callers h ∈ socketChains := by simp [chain, socketChains]
  have row := (saved_rows k.st chainMem k.found).2 wait blocked
  rw [chain] at row
  obtain ⟨lo, hi, _, pre, _⟩ := row
  obtain ⟨sites, args, _, _⟩ := K2d.saved_site k.parts.machine k.found k.carries
  have measured : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000ce ∧
      (Engine.syscallNumber entry.context).toNat = 0 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at sites
    omega
  obtain ⟨rdi, _, rdx, _, id, _, sock, _⟩ := pre (by omega)
  obtain ⟨opened, got, _⟩ := K2d.sockFd_target sock
  have small : reg (Pid1Prov.savedIssueContext entry) .rbx < 8 := by
    refine Nat.lt_of_not_le fun large => ?_
    have none := k.parts.machine.fds.1.2.2.2.2.2.2.2.2 _ large
    rw [none] at got
    cases got
  have nr : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq measured.2
  have fd : waitFd entry = reg (Pid1Prov.savedIssueContext entry) .rbx := by
    simp only [waitFd, args, BitVec.toNat_setWidth]
    change reg (Pid1Prov.savedIssueContext entry) .rdi % 2^32 = _
    rw [rdi, Nat.mod_eq_of_lt (by omega)]
  have one : (Engine.syscallArguments entry.context).arg3 = 1 := by
    rw [args]
    exact BitVec.eq_of_toNat_eq rdx
  obtain ⟨file, ⟨flags, shape⟩, slot⟩ := k.heartbeat_wait_at (.inl rfl) issued reblocked blocked nr one fd sock
  simp only [nr, one, ↓reduceIte] at shape
  exact ⟨file, flags, shape, slot⟩

end ProvableZdr.Gate.Proof.Boot
