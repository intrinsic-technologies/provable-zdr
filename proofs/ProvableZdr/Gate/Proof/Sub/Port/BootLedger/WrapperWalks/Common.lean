import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Frame
import ProvableZdr.Gate.Census.Prov.Wrappers
import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Proof.WriteCensus.Step
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr
import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots

/-! # Boot ledger walk through the wrappers: shared step facts

* `Moved`: the ledger facts a selected PID-1 instruction keeps (stages, descriptors, peers, gate
  bytes), and its action on every row ingredient and on `wrapperRow` at a fixed context.
* `ord_step`, `sys_step`, `ret_step`: an ordinary wrapper instruction, the `SYSCALL` issue and the
  wrapper's RET, each with its exact register and call-chain effect. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- The facts a selected PID-1 instruction carries from `(h, s)` to `(h', u)`. -/
structure Moved (h : List Edge) (s : KernelState) (h' : List Edge) (u : KernelState) : Prop where
  stage : ∀ st : Stage, st.Holds h → st.Holds h'
  fds : ∀ fd, descriptorFile? u pid1 fd = descriptorFile? s pid1 fd
  socks : ∀ t, u.external.socketForTarget? t = s.external.socketForTarget? t
  mem : ∀ a, Control.gateByte u a = Control.gateByte s a

section moved
variable {h h' : List Edge} {s u : KernelState} (mv : Moved h s h' u)
include mv

theorem MarkerOnly.moved (old : MarkerOnly s) : MarkerOnly u :=
  fun n f d => old n f (by rw [← mv.fds]; exact d)

theorem SockFd.moved {fd id : Nat} (old : SockFd s fd id) : SockFd u fd id := by
  unfold SockFd at *; rw [mv.fds]; exact old

theorem PeerFd.moved {fd port : Nat} (old : PeerFd s fd port) : PeerFd u fd port :=
  PeerFd.transport (mv.fds fd) mv.socks old

theorem ConnectPeer.moved {second fd} (old : ConnectPeer second s fd) : ConnectPeer second u fd :=
  old.transport (PeerFd.moved mv) (fun _ => LivePeerFd.transport (mv.fds fd) mv.socks)

theorem HeartbeatAt.moved {st : Nat → Stage} {fd : Nat} (old : HeartbeatAt st h s fd) :
    HeartbeatAt st h' u fd :=
  let ⟨id, a, b, c⟩ := old
  ⟨id, mv.stage _ a, b.moved mv, (st id).heartbeatPeer_transport (PeerFd.moved mv)
    (LivePeerFd.transport (mv.fds fd) mv.socks) c⟩

theorem SockaddrPart.moved {addr port n : Nat} (old : SockaddrPart s addr port n) :
    SockaddrPart u addr port n :=
  fun j lt => (mv.mem _).trans (old j lt)

/-- `wrapperRow` at a fixed context across a step. -/
theorem wrapperRow_moved {c : List Nat} {ctx : ThreadContext}
    (row : wrapperRow c .running h s ctx) : wrapperRow c .running h' u ctx := by
  unfold wrapperRow at row ⊢
  split at row
  · obtain ⟨a, b, c, d, e⟩ := row
    exact ⟨a, b, mv.stage _ c, d.moved mv, e⟩
  · obtain ⟨a, b, c, d, e⟩ := row
    exact ⟨a, b, mv.stage _ c, d.moved mv, e⟩
  · obtain ⟨a, b, c, d, e⟩ := row
    exact ⟨a, b, mv.stage _ c, d.moved mv, e⟩
  · obtain ⟨a, b, c, d, e⟩ := row
    exact ⟨a, b, mv.stage _ c, d.moved mv, e⟩
  · obtain ⟨a, b, c, d, e⟩ := row
    exact ⟨a, b, mv.stage _ c, d.moved mv, e⟩
  · obtain ⟨a, b, c, e⟩ := row
    exact ⟨a, b, mv.stage _ c, e⟩
  · obtain ⟨a, b, c, d, e, f⟩ := row
    refine ⟨a, b, c, d, fun p => ?_, fun p q => ?_⟩
    · obtain ⟨x, y⟩ := e p
      exact ⟨mv.stage _ x, y⟩
    · obtain ⟨id, x, y, fresh⟩ := f p q
      exact ⟨id, mv.stage _ x, y.moved mv, fresh.transport mv.socks⟩
  · obtain ⟨a, b, c, d, id, fd, e, f⟩ := row
    refine ⟨a, b, c, d, id, fd.moved mv, fun p => ?_, fun p q => ?_⟩
    · obtain ⟨x1, x2, x3, x4, x5⟩ := e p
      refine ⟨x1, fun bl => (x2 bl).moved mv, x3, x4, ?_⟩
      rcases x5 with ⟨y, mode, fresh⟩ | ⟨y1, _⟩
      · exact .inl ⟨mv.stage _ y, mode, fresh.transport mv.socks⟩
      · simp [Mode.blocked?] at y1
    · obtain ⟨x, y⟩ := f p q
      exact ⟨mv.stage _ x, y.moved mv⟩
  · obtain ⟨a, b, e, f⟩ := row
    refine ⟨a, b, fun p => ?_, fun p => ?_⟩
    · obtain ⟨x1, x2, x3, x4, x5⟩ := e p
      exact ⟨x1, x2, x3, x4, x5.moved mv⟩
    · obtain ⟨x, y⟩ := f p
      exact ⟨fun z => (x z).moved mv, fun z => (y z).moved mv⟩
  · obtain ⟨a, b, r, e, f⟩ := row
    refine ⟨a, b, r, fun p => ?_, fun p => ?_⟩
    · obtain ⟨x1, x2, x3, x4, x5⟩ := e p
      exact ⟨x1, x2, x3, x4, x5.moved mv⟩
    · obtain ⟨x, y⟩ := f p
      refine ⟨fun z => (x z).moved mv, fun z => ?_⟩
      obtain ⟨b, y1, y2, y3⟩ := y z
      exact ⟨b, y1.moved mv, (mv.mem _).trans y2, y3⟩
  · obtain ⟨a, b, e, f⟩ := row
    refine ⟨a, b, fun p => ?_, fun p q => mv.stage _ (f p q)⟩
    obtain ⟨x1, x2, x3⟩ := e p
    exact ⟨x1, x2, x3.moved mv⟩
  · exact row.elim

end moved

theorem capture_RIP (s : KernelState) : (ThreadContext.capture s).RIP = s.RIP := rfl

/-- The wrapper chains dispatch `bootRow` to `wrapperRow`. -/
theorem bootRow_wrap {h : List Edge} {s : KernelState} {mode : Mode} {ctx : ThreadContext}
    (chain : callers h ∈ markerChains ∨ callers h ∈ socketChains) :
    bootRow h s mode ctx = wrapperRow (callers h) mode h s ctx := by
  unfold bootRow
  simp only [markerChains, socketChains, List.mem_cons, List.not_mem_nil, or_false] at chain
  rcases chain with (c | c | c | c | c | c) | (c | c | c | c | c | c | c) <;> rw [c] <;> rfl

theorem captureGet (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by cases r <;> rfl

theorem callers_keep {h : List Edge} {e : Edge} (keep : stackChange e = .keep) :
    callers (h ++ [e]) = callers h := by
  unfold callers; rw [callStack_snoc, keep]; rfl

theorem callers_pop {h : List Edge} {e : Edge} (pop : stackChange e = .pop) :
    callers (h ++ [e]) = (callers h).tail := by
  unfold callers; rw [callStack_snoc, pop]; simp [adjustStack, List.map_tail]

/-- The `Moved` facts of a selected PID-1 instruction whose memory footprint is empty. -/
theorem moved_of_run {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (mem : ∀ a, Control.gateByte u a = Control.gateByte s a) :
    Moved h s (h ++ [⟨s, .run i, u, es⟩]) u :=
  let ⟨a, b, _⟩ := run_frame inv mi active step
  ⟨a, b, run_sockets inv mi active step, mem⟩

/-- An ordinary instruction of a certified wrapper prefix. -/
theorem ord_step {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    {b : Nat × List Census.Prov.Instruction} {op : Census.Prov.Instruction}
    (blk : b ∈ Census.Prov.Wrappers.blocks) (mem : op ∈ b.2)
    (pc : s.RIP = BitVec.ofNat 64 op.pc) (small : op.next < 2^64)
    (ws : WriteCensus.WriteSpec (BitVec.ofNat 64 op.pc) .none) :
    Control.selected u ∧ callers (h ++ [⟨s, .run i, u, es⟩]) = callers h ∧
      (ThreadContext.capture u).RIP.toNat = op.next ∧
      (∀ r, (ThreadContext.capture u).get r =
        if r = op.dest then op.source.value s else (ThreadContext.capture s).get r) ∧
      Moved h s (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨assign, flow⟩ := Census.Prov.Wrappers.certified b blk op mem
  obtain ⟨rows, ⟨_, keep⟩, dst⟩ := flow inv active pc step
  refine ⟨⟨rows.current.trans active.1, rows.task ▸ active.2⟩, callers_keep keep, ?_, ?_,
    moved_of_run inv mi active step fun a => (ws inv active pc step).1 a (fun x => x)⟩
  · change u.RIP.toNat = _
    rw [dst.1]; exact Nat.mod_eq_of_lt small
  · intro r
    rw [captureGet, captureGet, assign inv.endpoint.refined.machine active pc step r]

open LinuxUserProofs X86.UserProcess in
/-- The `SYSCALL` issue: PID 1 enters `.syscall entry`, whose saved context is the issuing
context up to RCX and R11. -/
theorem sys_step {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (site : s.RIP ∈ syscallPCs) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      (Pid1Prov.savedIssueContext entry).RIP = s.RIP ∧
      (∀ r, r ≠ .rcx → r ≠ .r11 →
        (Pid1Prov.savedIssueContext entry).get r = (ThreadContext.capture s).get r) ∧
      callers (h ++ [⟨s, .run i, u, es⟩]) = callers h ∧
      Moved h s (h ++ [⟨s, .run i, u, es⟩]) u := by
  have keeps : ∀ p ∈ syscallPCs.map BitVec.toNat, gateKeepsFrames p = true := by decide +kernel
  have keep := stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) (keeps _ (List.mem_map_of_mem site))
  have mv := moved_of_run inv mi active step fun a =>
    (WriteCensus.writeSpec_of_syscall site inv active rfl step).1 a (fun x => x)
  obtain ⟨t, _, rfl, _⟩ := Pid1Prov.measuredSyscall_pending inv active site step
  let e := LinuxUserProofs.Syscall.entryOf (attemptState s i.bits)
  have found : (Syscall.pending s pid1 t i.bits).external.task? pid1 =
      some {t with phase := .syscall e} := by
    simp [LinuxUserProofs.Syscall.pending, e, LinuxUserProofs.Syscall.entryOf, LinuxUserProofs.task?_setTask]
  refine ⟨_, e, found, rfl, ?_, fun r r1 r11 => ?_, callers_keep keep, mv⟩
  · have r := (privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.syscall_after_rcx) s i.bits
    change BitVec.sub e.returnPoint.rip 2 = s.RIP
    change BitVec.sub (SyscallEntry.returnPoint ⟨ThreadContext.capture
      (Syscall.afterSyscall (attemptState s i.bits))⟩).rip 2 = s.RIP
    rw [r]
    change (s.RIP : BitVec 64) + 2 - 2 = s.RIP
    exact BitVec.add_sub_cancel _ _
  · change e.context.get r = _
    rw [captureGet]
    apply (privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.syscall_after_reg)
    · cases r <;> simp_all <;> decide
    · cases r <;> simp_all <;> decide

/-- The CALL length at a frame whose CALL PC is known. -/
theorem continuation_of_head {h : List Edge} {f : CallFrame} {tail : List CallFrame}
    {c : Nat} {rest : List Nat} (cs : callStack h = f :: tail) (hc : callers h = c :: rest)
    (len : gateCallLength c = some 5) (small : c + 5 < 2^64) :
    f.continuation.toNat = c + 5 := by
  have hd : f.edge.before.RIP.toNat = c := by
    unfold callers at hc; rw [cs] at hc; exact (List.cons.inj hc).1
  obtain ⟨_, _, _, _, _, size⟩ := callStack_origin (show f ∈ callStack h by rw [cs]; simp)
  rw [hd, len] at size
  have five : f.length = 5 := (Option.some.inj size).symm
  change (BitVec.add (n := 64) f.edge.before.RIP (BitVec.ofNat 64 f.length)).toNat = _
  rw [five, BitVec.add_eq, BitVec.toNat_add]
  change (f.edge.before.RIP.toNat + _) % _ = _
  rw [hd]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The wrapper's RET: back to the caller's continuation with every register but RSP kept. -/
theorem ret_step {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3)
    {c : Nat} {rest : List Nat} (hc : callers h = c :: rest)
    (len : gateCallLength c = some 5) (small : c + 5 < 2^64) :
    Control.selected u ∧ callers (h ++ [⟨s, .run i, u, es⟩]) = rest ∧
      (ThreadContext.capture u).RIP.toNat = c + 5 ∧
      (ThreadContext.capture u).get .rsp = (ThreadContext.capture s).get .rsp + 8 ∧
      (∀ r, r ≠ .rsp → (ThreadContext.capture u).get r = (ThreadContext.capture s).get r) ∧
      Moved h s (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  obtain ⟨_, rsp, ext, regs⟩ := AttestEnc.gate_ret_all m active lo hi opcode step
  obtain ⟨_, pop, top, _, _⟩ := gate_ret_execution m active lo hi opcode step
  obtain ⟨f, tail, cs, slot⟩ :=
    (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch)
      parts.stack.toSS inv active lo hi opcode
  have saved := parts.liveFrames f (by rw [cs]; simp)
  have cont := saved.stackTop_eq active slot
  have sel : Control.selected u := by unfold Control.selected; rw [ext]; exact active
  refine ⟨sel, ?_, ?_, ?_, fun r ne => ?_, moved_of_run inv parts.machine active step
    fun a => by unfold Control.gateByte; rw [ext]⟩
  · rw [callers_pop pop, hc]; rfl
  · change u.RIP.toNat = _
    rw [top, cont]
    exact continuation_of_head cs hc len small
  · rw [captureGet, captureGet]; exact rsp
  · rw [captureGet, captureGet]; exact regs r ne

end ProvableZdr.Gate.Proof.Boot
