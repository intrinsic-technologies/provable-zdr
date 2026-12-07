import ProvableZdr.Gate.Proof.ReceiveRunSilent
import ProvableZdr.Gate.Proof.AttestSiteRows
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import LinuxUserProofs.Process.ScheduleFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! Header preparation through parent instructions, parked contexts and peer decisions.
Taking the source components separately keeps this module below the joint invariant
that uses it.
-/

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The session's port-5000 connect has been observed in `h`. -/
def SessionConnected (h : List Edge) : Prop :=
  ∃ e ∈ h, ∃ (id cid : Nat) (flag : Bool),
    SocketOp.connect id cid 5000 flag ∈ e.events.filterMap installed.vsock.output

theorem SessionConnected.mono {h : List Edge} (old : SessionConnected h) (rest : List Edge) :
    SessionConnected (h ++ rest) := by
  obtain ⟨e, mem, event⟩ := old
  exact ⟨e, List.mem_append_left rest mem, event⟩

/-- Session preparation at one PID-1 context in the header setup. -/
def HeaderPrepAt (h : List Edge) (s : KernelState) (ctx : Machine.ThreadContext) : Prop :=
  ∃ ch : SessionFd, ch.live installed s ∧
    ReadCursor installed h s .header ((ctx.get .rsp).toNat + 8) ByteArray.empty ∧
    ((ctx.get .r15).setWidth 32).toNat = ch.fd ∧
    (ctx.RIP.toNat = 0x400b5d ∨ ctx.RIP.toNat = 0x400b66 →
      (ctx.get .rbx).toNat = (ctx.get .rsp).toNat + 8) ∧
    (ctx.RIP.toNat = 0x400b69 ∨ ctx.RIP.toNat = 0x400b6f →
      (ctx.get .r12).toNat = (ctx.get .rsp).toNat + 8) ∧
    (ctx.RIP.toNat = 0x400b6f → (ctx.get .r13).toNat = 8) ∧ SessionConnected h

/-- Session preparation, carried: whenever PID 1's context (live or parked,
`Control.scrubContext`) is in the header setup, its facts hold. Its only entries are the
measured predecessors of `0x400b5d` (`0x400b56` at boot, the record loop's `jmp` at `0x401146`);
`0x400b6f` has the single predecessor `0x400b69` (the loop's back edges go to `0x400b70`). -/
def HeaderPrep (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ headerPcs → HeaderPrepAt h s ctx

/-- Forward facts at the predecessors of `0x400b5d`: the live session descriptor in R15
(`0x400ad8` after the port-5000 connect, reloaded from `CONFIG+8` at `0x40113f`), RBX = RSP + 8
(`0x400a32`, callee-saved in `gate_main`'s body), and the empty header cursor of a completed
frame (`cut-arrival-split.md`: `Boot.readFrame_of_boot_prefix`, `RecordBack`). -/
def ReadFrameEntry (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → s.RIP.toNat = 0x400b56 ∨ s.RIP.toNat = 0x401146 →
    ∃ ch : SessionFd, ch.live installed s ∧
      ReadCursor installed h s .header ((s.regValue .rsp).toNat + 8) ByteArray.empty ∧
      (s.regValue .r15 |>.setWidth 32).toNat = ch.fd ∧
      (s.regValue .rbx).toNat = (s.regValue .rsp).toNat + 8 ∧ SessionConnected h

open CallSetup

private def headerPreds : Nat → List Nat
  | 0x400b5d => [0x400b56, 0x401146]
  | 0x400b66 => [0x400b5d]
  | 0x400b69 => [0x400b66]
  | 0x400b6f => [0x400b69]
  | _ => []

set_option maxRecDepth 16384 in
private theorem header_census : ∀ n ∈ Extra.headerPcs,
    0x400000 < n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧
    savedContinuation n = false ∧ (∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n) ∧
    ((previousStart n).toList ++ gateDirectSources n) = headerPreds n := by decide +kernel

set_option maxRecDepth 8192 in
/-- On an actual edge into setup, the original context is either unchanged or the
selected parent executed one of the five measured predecessor instructions. -/
private theorem header_route {h s w d u es ctx} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before)
    (past : PriorTransfers h) (step : Engine.step P s d = .next u es)
    (visible : Control.scrubContext u = some ctx) (member : ctx.RIP.toNat ∈ Extra.headerPcs) :
    (parentInstruction ⟨s,d,u,es⟩ = none ∧ Control.scrubContext s = some ctx) ∨
    (∃ i, d = .run i ∧ Control.selected s ∧ s.RIP.toNat ∈ headerPreds ctx.RIP.toNat) := by
  obtain ⟨lo, hi, single, table, saved, crypto, preds⟩ := header_census _ member
  have atTarget : parentAt u ctx.RIP := ⟨ctx, visible, rfl⟩
  cases rec : parentInstruction ⟨s,d,u,es⟩ with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    cases old : Control.scrubContext s with
    | some prior =>
      have same := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed inv mi step rec old
      exact congrArg some (Option.some.inj (same.symm.trans visible))
    | none =>
      obtain ⟨pc, listed, ret⟩ := hiddenContextInstall (e := ⟨s,d,u,es⟩) inv mi step old visible
      have away : ∀ n ∈ Extra.headerPcs, ∀ p ∈ syscallPCs.map BitVec.toNat, p + 2 ≠ n := by decide
      have small : ∀ p ∈ syscallPCs.map BitVec.toNat, p + 2 < 2^64 := by decide
      have lp : pc.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map.mpr ⟨pc, listed, rfl⟩
      apply False.elim (away _ member _ lp ?_)
      rw [ret]
      change pc.toNat + 2 = (pc + 2).toNat
      rw [BitVec.toNat_add]
      exact (Nat.mod_eq_of_lt (small _ lp)).symm
  | some pc =>
    obtain ⟨i, decision, on, ip⟩ := parentInstruction_source rec
    right
    refine ⟨i, decision, on, ?_⟩
    by_cases live : Control.LiveCrypto h s
    · rcases live_gate_arrival live step atTarget (Nat.le_of_lt lo) hi with idle | ⟨_, _, _, _, _, call⟩
      · cases idle.1.symm.trans rec
      · exact (crypto _ call.call rfl).elim
    have arr := Census.selectedRunTransfer_local Coverage.retTransfer_of_machineStack
      Receive.pid1VisibleKept_closed inv mi machines step past
      decision on live lo hi atTarget
    rw [← preds]
    cases arr with
    | idle quiet _ => cases quiet.symm.trans rec
    | next other ran _ adj _ =>
      obtain rfl := Option.some.inj (ran.symm.trans rec)
      rw [ip, adj]
      exact List.mem_append_left _ (by simp)
    | direct low high branch =>
      exact List.mem_append_right _ (relative_source_listed low high (Nat.le_of_lt lo) hi branch)
    | repeated hit => exact (single hit).elim
    | indirect hit => exact (table hit).elim
    | continuation hit => simp [saved] at hit

private structure HeaderObservations (h : List Edge) (e : Edge) : Prop where
  live : ∀ ch : SessionFd, ch.live installed e.before → ch.live installed e.after
  pending : (monAt installed (h ++ [e])).session.pending = (monAt installed h).session.pending
  empty : ∀ a, bytesAt e.before a ByteArray.empty → bytesAt e.after a ByteArray.empty

private theorem cursor_next {h e a} (frame : HeaderObservations h e)
    (old : ReadCursor installed h e.before .header a .empty) :
    ReadCursor installed (h ++ [e]) e.after .header a .empty :=
  ⟨frame.pending.trans old.pending, old.remaining, frame.empty _ old.buffer, fun _ _ eq => nomatch eq⟩

private theorem run_observations {h s w i u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (backing : ∃ b, u.external = {s.external with backing := b}) :
    HeaderObservations h ⟨s,.run i,u,es⟩ := by
  obtain ⟨b, ext⟩ := backing
  obtain ⟨rfl, log⟩ := Receive.pid1_run_silent mi on.1 step
  refine ⟨?_, ?_, ?_⟩
  · intro ch live
    obtain ⟨fd, file, desc, sock, peer⟩ := live
    refine ⟨?_, file, ?_, sock, ?_⟩
    · change descriptorId u pid1 ch.fd = _
      unfold descriptorId
      rw [ext]
      exact fd
    · change u.external.openFiles.openFiles.get? _ = _
      rw [ext]
      exact desc
    · rw [LinuxLemmas.peer_eq] at peer ⊢
      change ((u.external.socketForTarget? file.target).bind _) = _
      rw [ext]
      exact peer
  · rw [(Successor.run_observations (h := h) (i := i) on.1 log).2]
  · intro addr _
    obtain ⟨ref, _, spaceId⟩ := inv.endpoint.refined.machine.user on
    have pid := TaskAt.lookup ref.toTaskAt
    obtain ⟨_, _, _, sp, _, space, _⟩ := inv.endpoint.refined.machine.images.source
    have vm : s.external.space? ref.task.space = some sp := spaceId ▸ space
    have pu : u.external.task? pid1 = some ref.task := by rw [ext]; exact pid
    have vu : u.external.space? ref.task.space = some sp := by rw [ext]; exact vm
    change bytesAt u addr ByteArray.empty
    simp [bytesAt, memory, pu, vu, AddressSpace.readPrefix, octets, guard, pure]
    rfl

open Census.F400980P0

private theorem header_run {h s w i u es ctx} (inv : Invariant installed h s w)
    (mi : MachineInv s) (session : Extra.HeaderPrep h s) (entry : Extra.ReadFrameEntry h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (visible : Control.scrubContext u = some ctx)
    (member : ctx.RIP.toNat ∈ Extra.headerPcs) (fromPC : s.RIP.toNat ∈ headerPreds ctx.RIP.toNat) :
    Extra.HeaderPrepAt (h ++ [⟨s,.run i,u,es⟩]) u ctx := by
  have finish {ch : SessionFd}
      (ext : ∃ b, u.external = {s.external with backing := b})
      (live : ch.live installed s)
      (cursor : ReadCursor installed h s .header ((s.regValue .rsp).toNat + 8) .empty)
      (fd : ((s.regValue .r15).setWidth 32).toNat = ch.fd)
      (sp : u.regValue .rsp = s.regValue .rsp) (keepFd : u.regValue .r15 = s.regValue .r15)
      (early : ctx.RIP.toNat = 0x400b5d ∨ ctx.RIP.toNat = 0x400b66 →
        (u.regValue .rbx).toNat = (s.regValue .rsp).toNat + 8)
      (late : ctx.RIP.toNat = 0x400b69 ∨ ctx.RIP.toNat = 0x400b6f →
        (u.regValue .r12).toNat = (s.regValue .rsp).toNat + 8)
      (last : ctx.RIP.toNat = 0x400b6f → (u.regValue .r13).toNat = 8)
      (conn : Extra.SessionConnected h) :
      Extra.HeaderPrepAt (h ++ [⟨s,.run i,u,es⟩]) u ctx := by
    have frame := run_observations inv mi on step ext
    obtain ⟨b, eq⟩ := ext
    have selected : Control.selected u := by
      unfold Control.selected
      rw [eq]
      exact on
    obtain rfl := Option.some.inj ((Control.activeContext selected.1 selected.2).symm.trans visible)
    change Extra.HeaderPrepAt _ u (Machine.ThreadContext.capture u)
    refine ⟨ch, frame.live ch live, ?_, ?_, ?_, ?_, last, conn.mono _⟩
    · change ReadCursor installed _ u .header ((u.regValue .rsp).toNat + 8) .empty
      rw [sp]
      exact cursor_next frame cursor
    · change ((u.regValue .r15).setWidth 32).toNat = ch.fd
      rwa [keepFd]
    · intro p
      exact (early p).trans (congrArg (fun v : BitVec 64 => v.toNat + 8) sp.symm)
    · intro p
      exact (late p).trans (congrArg (fun v : BitVec 64 => v.toNat + 8) sp.symm)
  have old {pc : Nat} (mem : pc ∈ Extra.headerPcs) (ip : s.RIP.toNat = pc) :=
    session _ (Control.activeContext on.1 on.2) (ip ▸ mem)
  have m := inv.endpoint.refined.machine
  simp only [Extra.headerPcs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with dest | dest | dest | dest <;> rw [dest] at fromPC
  · change s.RIP.toNat ∈ [0x400b56,0x401146] at fromPC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at fromPC
    obtain ⟨ch, live, cursor, fd, bx, conn⟩ := entry on fromPC
    rcases fromPC with first | back
    · have pc : s.RIP = 0x400b56 := BitVec.toNat_inj.mp first
      obtain ⟨eff, ext⟩ := row400b56.step m on pc step
      have keepBx : u.regValue .rbx = s.regValue .rbx :=
        eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
      exact finish ⟨_,ext⟩ live cursor fd
        (eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl)
        (eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl)
        (fun _ => keepBx ▸ bx) (by simp [dest]) (by simp [dest]) conn
    · have pc : s.RIP = 0x401146 := BitVec.toNat_inj.mp back
      obtain ⟨ext, regs, _⟩ := (JumpForm.jmp32 0xfffffa12).step m on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
      have keep (r) : u.regValue r = s.regValue r := by unfold X86.State.regValue; rw [regs]
      exact finish ⟨_, ext⟩ live cursor fd (keep _) (keep _)
        (fun _ => keep .rbx ▸ bx) (by simp [dest]) (by simp [dest]) conn
  · have ip : s.RIP.toNat = 0x400b5d := List.mem_singleton.mp fromPC
    obtain ⟨ch, live, cursor, fd, bx, _, _, conn⟩ := old (by decide) ip
    obtain ⟨eff, ext⟩ := row400b5d.step m on (BitVec.toNat_inj.mp ip) step
    have keepBx : u.regValue .rbx = s.regValue .rbx :=
      eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
    exact finish ⟨_,ext⟩ live cursor fd
      (eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl)
      (eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl)
      (fun _ => keepBx ▸ bx (.inl ip)) (by simp [dest]) (by simp [dest]) conn
  · have ip : s.RIP.toNat = 0x400b66 := List.mem_singleton.mp fromPC
    obtain ⟨ch, live, cursor, fd, bx, _, _, conn⟩ := old (by decide) ip
    obtain ⟨eff, ext⟩ := row400b66.step m on (BitVec.toNat_inj.mp ip) step
    have copy : u.regValue .r12 = s.regValue .rbx := eff.writes
    exact finish ⟨_,ext⟩ live cursor fd
      (eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl)
      (eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl)
      (by simp [dest]) (fun _ => copy ▸ bx (.inr ip)) (by simp [dest]) conn
  · have ip : s.RIP.toNat = 0x400b69 := List.mem_singleton.mp fromPC
    obtain ⟨ch, live, cursor, fd, _, ptr, _, conn⟩ := old (by decide) ip
    obtain ⟨eff, ext⟩ := row400b69.step m on (BitVec.toNat_inj.mp ip) step
    have keepPtr : u.regValue .r12 = s.regValue .r12 :=
      eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    have count : u.regValue .r13 = 8 := eff.writes
    exact finish ⟨_,ext⟩ live cursor fd
      (eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl)
      (eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl)
      (by simp [dest]) (fun _ => keepPtr ▸ ptr (.inl ip)) (fun _ => count ▸ rfl) conn

/-- After supplying entry as in the original claim, the only remaining inputs
are observations of the current idle edge with PID 1 already visible in setup. -/
private theorem session_of_idle_frame {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before)
    (past : PriorTransfers h) (session : Extra.HeaderPrep h s) (entry : Extra.ReadFrameEntry h s)
    (step : Engine.step P s d = .next u es)
    (idleFrame : ∀ ctx, parentInstruction ⟨s,d,u,es⟩ = none →
      Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ Extra.headerPcs →
      HeaderObservations h ⟨s,d,u,es⟩) : Extra.HeaderPrep (h ++ [⟨s,d,u,es⟩]) u := by
  intro ctx visible member
  rcases header_route inv mi machines past step visible member with ⟨idle, old⟩ | ⟨i, rfl, on, pred⟩
  · obtain ⟨ch, live, cursor, fd, early, late, last, conn⟩ := session ctx old member
    have frame := idleFrame ctx idle old member
    exact ⟨ch, frame.live ch live, cursor_next frame cursor, fd, early, late, last, conn.mono _⟩
  · exact header_run inv mi session entry on step visible member pred

private theorem schedule_observations {h s u task newer}
    (found : s.external.task? pid1 = some task) (after : u.external.task? pid1 = some newer)
    (table : newer.fileTable = task.fileTable) (space : newer.space = task.space)
    (rest : u.external = {s.external with tasks := u.external.tasks, current := u.external.current}) :
    HeaderObservations h ⟨s,.schedule pid1,u,[]⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro ch live
    obtain ⟨fd, file, desc, sock, peer⟩ := live
    refine ⟨?_, file, ?_, sock, ?_⟩
    · change descriptorId u pid1 ch.fd = _
      simp only [descriptorId, found, after, Bind.bind, Option.bind, table] at fd ⊢
      rw [rest]
      exact fd
    · change u.external.openFiles.openFiles.get? _ = _
      rw [rest]
      exact desc
    · rw [LinuxLemmas.peer_eq] at peer ⊢
      change ((u.external.socketForTarget? file.target).bind _) = _
      rw [rest]
      exact peer
  · let e := Edge.mk s (.schedule pid1) u []
    have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [rest]
    have ns := nsm_silent (e := e) log
    have obs (m : Monitor) : observe installed m e = m := by
      simp [observe, show e.call = none from rfl, show e.events = [] from rfl, ns, Id.run, bind, pure]
    change (monAt installed (h ++ [e])).session.pending = _
    simp [monAt, monitor, List.foldl_append, obs]
  · intro a old
    change bytesAt u a .empty
    change bytesAt s a .empty at old
    simp only [bytesAt, memory, found, after, Bind.bind, Option.bind, space] at old ⊢
    rw [rest]
    exact old

/-- Session preservation from the header exclusion at the source. -/
theorem session_of_no_child {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before)
    (past : PriorTransfers h) (session : Extra.HeaderPrep h s) (entry : Extra.ReadFrameEntry h s) (alone : HeaderNoChild h s)
    (step : Engine.step P s d = .next u es) : Extra.HeaderPrep (h ++ [⟨s,d,u,es⟩]) u := by
  apply session_of_idle_frame inv mi machines past session entry step
  intro ctx idle vis member
  have noChild := alone _ vis member
  have dom : ProcessDomain s.external none := noChild ▸ inv.endpoint.refined.lifetime.domain
  have missing {tid : Tid} (other : tid ≠ pid1) : s.external.task? tid = none := by
    cases row : s.external.task? tid with
    | none => rfl
    | some t => exact (other (dom.onlyTask _ _ row)).elim
  obtain ⟨task, found, gid, _, _⟩ := mi.pid1.pid1Process.task
  have visible : (task.phase = .user ∧ s.external.current = some pid1) ∨ task.phase = .parked ctx := by
    cases ph : task.phase <;> simp [Control.scrubContext, found, ph, bind, Option.bind, pure] at vis
    case parked c => exact .inr (congrArg Task.Phase.parked vis)
    case user =>
      by_cases cur : s.external.current = some pid1
      · exact .inl ⟨rfl, cur⟩
      · simp [cur, guard, failure] at vis
  cases d with
  | network id event =>
    have view := EngineProjection.network_view step
    have same := congrArg EngineProjection.EngineSocketView.machine view
    obtain ⟨_, mon⟩ := network_observations (h := h)
      (network_silent step (network_no_events mi.sockets step)) (network_no_events mi.sockets step)
    refine ⟨fun _ live => SessionFd.live_network live step, ?_, ?_⟩
    · rw [mon]
    · intro a old
      have eq := congrArg (fun (k : KernelState) => bytesAt k a .empty) same
      change bytesAt u a .empty = bytesAt s a .empty at eq
      exact eq.symm ▸ old
  | trigger file ans => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim
  | resume tid ans =>
    have reject := VM.engine_resume_notBlocked (p := P) (s := s) tid ans (by
      intro t row entry wait
      obtain rfl := dom.onlyTask _ _ row
      cases Option.some.inj (found.symm.trans row)
      rcases visible with ⟨user, _⟩ | parked <;> simp [*])
    rw [reject] at step
    contradiction
  | run i =>
    cases cur : s.external.current with
    | none => simp [Engine.step, cur] at step
    | some tid =>
      by_cases who : tid = pid1
      · subst tid
        have sel := run_selected cur step
        simp [parentInstruction, sel.1, sel.2] at idle
      · simp [Engine.step, cur, KernelData.userExecution?, KernelData.taskAt?, missing who] at step
  | reply ans =>
    cases cur : s.external.current with
    | none =>
      have notify : s.external.notifyParent ans = none := by
        cases n : s.external.notifyingChild with
        | none => simp [KernelData.notifyParent, n]
        | some pid =>
          cases g : s.external.process? pid with
          | none => simp [KernelData.notifyParent, n, g]
          | some group => simp [KernelData.notifyParent, n, g, dom.allGroupsLive inv.endpoint.pid1Process g]
      simp [Engine.step, cur, notify] at step
    | some tid =>
      by_cases who : tid = pid1
      · subst tid
        have off : s.external.pendingSyscall? pid1 = none := by
          obtain ⟨ref, atTask, refTask⟩ := taskAt?_of_task? found
          rcases visible with ⟨user, _⟩ | parked <;>
            simp [KernelData.pendingSyscall?, *, Task.Phase.syscallEntry?]
        rw [reply_rejected_of_settled cur mi.pid1.settled off] at step
        contradiction
      · have noTask := missing who
        simp [Engine.step, cur, KernelData.pendingSyscall?, KernelData.taskAt?, noTask] at step
  | schedule tid =>
    by_cases who : tid = pid1
    · subst tid
      rcases visible with ⟨user, cur⟩ | parked
      · rw [VM.engine_schedule_current cur found (.inl user)] at step
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
        exact schedule_observations found found rfl rfl rfl
      · obtain ⟨group, lookup, keep, _⟩ := mi.pid1.pid1Process.group
        have lives : (s.external.process? task.process).bind (·.groupExit) = none := by rw [gid, lookup]; exact keep
        obtain ⟨target, atTarget, eq⟩ := taskAt?_of_task? found
        have cur : s.external.current = none := by
          cases current : s.external.current with
          | none => rfl
          | some tid =>
            by_cases same : tid = pid1
            · subst tid
              simp [Engine.step, current, Engine.schedule, atTarget, eq, parked, Id.run, Pure.pure] at step
            · simp [Engine.step, current, Engine.schedule, atTarget, eq, parked, same, missing same,
                lives, Id.run, Pure.pure] at step
        obtain ⟨rfl, rfl⟩ := TwoProcessFrame.schedule_idle_parked cur found parked
          (inv.endpoint.pid1Quiet.not_pending found) (mi.pid1.settled _ found).notify lives step
        let k := ({s.external with current := some pid1} : KernelData).setTask pid1 {task with phase := .user}
        let resumed : KernelState := {ctx.installUser s with external := k}
        have installed : resumed.external.task? pid1 = some {task with phase := .user} := by
          simp [resumed, k, task?_setTask]
        exact schedule_observations found installed rfl rfl rfl
    · rw [VM.engine_schedule_absent (missing who)] at step
      contradiction

end ProvableZdr.Gate.Proof.Extra
