import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts
import ProvableZdr.Gate.Proof.Sub.ReadParts.BlockedSession
import ProvableZdr.Gate.Proof.Sub.ReadParts.Machine
import ProvableZdr.Gate.Proof.ReadMachineHistory
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.SegmentLayout
import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Contracts.Wire.ReadFrameReply
import ProvableZdr.Gate.Contracts.Wire.ReadFrameControl
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Contracts.Reply.SessionStage

/-!
# The wire refinement after a PID-1 read at the read site

The `wire` field of `ReadSuccessor`. After the read PID 1 is live at the wrapper's
`ret` (`0x4000d0`), parked there, or blocked in the read again (`ReadControl`). The
site stays `.readFrame`, and only three wire fields say something:
- `returnedRead` when PID 1 is live: the completed call is this edge, with the source
  `reading` witness, the result in `rax`, and the kept buffer prefix plus the copied bytes;
- `reading` when PID 1 is blocked: the resume is the same call on the same session
  description (`ReadBlockedSession`);
- `attested`: the source key. A read adds no draws, and the scalar slot `0x451040`
  lies outside the read buffer.

`readSuccessor_wire_core` takes the facts owned elsewhere as explicit hypotheses:
the receiving phase (`ReadSitePhase`), the classified outcome
(`ReadCallClassified`), the kernel frame (`ReadReplyFrame`), `ReadControl`
and the BSS frame (`readSuccessor_control` and `readSite_bssFrame`), the
header-read stack pointer (`HeaderReadRsp`, `rsp_at_headerRead_of_archive`)
and `ReadBlockedSession` (statement in `BlockedSession.lean`).
`readSuccessor_wire_of` assembles it from the named premises.
-/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Wire GateContract

/-! ### Sites, calls and results -/

theorem enterSite_readRet {s : KernelState} (rip : s.RIP = 0x4000d0) : enterSite s = none := by
  unfold enterSite
  rw [rip]
  split
  · rfl
  · split
    next mem => exact absurd mem (by decide)
    next => rfl

theorem enterSite_away {s : KernelState} (away : s.external.current ≠ some pid1) : enterSite s = none := by
  unfold enterSite
  simp [away]

theorem siteAt_snoc_of_enter {h : List Edge} {e : Edge} (site : siteAt h e.before = .readFrame)
    (none : enterSite e.after = none) : siteAt (h ++ [e]) e.after = .readFrame := by
  have old := site
  simp only [siteAt] at old ⊢
  rw [none, Option.getD_none, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact old

theorem call_result {e : Edge} {c : Call} (call : e.call = some c) (pid : c.tid = pid1) :
    c.result = (Contracts.Attempt.callValue e.after pid1).map BitVec.toInt := by
  obtain ⟨before, d, after, es⟩ := e
  cases d with
  | reply a =>
    obtain ⟨_, _, _, _, obs⟩ := Contracts.Attempt.call_reply rfl call
    rw [obs, pid]
  | resume tid a =>
    obtain ⟨who, _, _, _, _, _, _, _, obs⟩ := Contracts.Attempt.call_resume rfl call
    rw [obs, ← who, pid]
  | _ => simp [Edge.call] at call

theorem capture_rax (s : KernelState) :
    (Machine.ThreadContext.capture s).get .rax = s.regValue .rax := rfl

theorem call_result_user {e : Edge} {c : Call} (call : e.call = some c) (pid : c.tid = pid1)
    (user : gateUser e.after) : c.result = some (e.after.regValue .rax).toInt := by
  rw [call_result call pid]
  obtain ⟨_, any⟩ := user
  cases ht : e.after.external.task? pid1 with
  | none => rw [ht] at any; cases any
  | some t =>
    rw [ht] at any
    cases hph : t.phase <;> simp [hph, Task.Phase.isUser] at any
    simp [Contracts.Attempt.callValue, ht, hph, capture_rax]

theorem call_result_blocked {e : Edge} {c : Call} (call : e.call = some c) (pid : c.tid = pid1)
    {task entry wait} (found : e.after.external.task? pid1 = some task)
    (park : task.phase = .blocked entry wait) : c.result = none := by
  rw [call_result call pid]
  simp [Contracts.Attempt.callValue, found, park]

/-- No PID-1 call can leave a state in which PID 1 is neither selected nor blocked. -/
theorem no_pid1_call_unblocked {u d' u' es' c'} (away : u.external.current ≠ some pid1)
    (notBlocked : ∀ task entry wait, u.external.task? pid1 = some task → task.phase ≠ .blocked entry wait)
    (called : (Edge.mk u d' u' es').call = some c') (parent : c'.tid = pid1) : False := by
  cases d' with
  | reply a =>
    obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl called
    obtain ⟨_, _, current⟩ := Contracts.Attempt.ref_task ref
    exact away (parent ▸ current)
  | resume tid a =>
    obtain ⟨who, task, entry, wait, found, phase, _⟩ := Contracts.Attempt.call_resume rfl called
    rw [← who, parent] at found
    exact notBlocked task entry wait found phase
  | _ => simp [Edge.call] at called

/-! ### Buffer bytes -/

/-! ### Session phase -/

set_option quotPrecheck false
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch

/-- A dispatched frame reaches `.load key` (or a frame sent before it) only from `.load key`. -/
theorem dispatch_load_before {t : Session} {f : Frame} {key : ByteArray}
    (loaded : (Dispatch t f).phase = .load key ∨ ∃ g, (Dispatch t f).phase = .sending g (.load key)) :
    t.phase = .load key := by
  rw [read_dispatch_eq] at loaded
  simp only [Contracts.Attempt.emit_def, Contracts.Attempt.sendFrame_def, Contracts.Attempt.pause_def,
    Contracts.Reply.rejectLoad_eqn] at loaded
  repeat' split at loaded
  all_goals simp_all

/-- After a read from a receiving phase, a `.load key` phase (or a frame sent before it)
was already `.load key`. -/
theorem phase_load_before {e c} {a b : Session} (reading : Receiving a.phase) (trace : ReadTrace e c a b)
    {key : ByteArray} (loaded : b.phase = .load key ∨ ∃ g, b.phase = .sending g (.load key)) :
    a.phase = .load key := by
  have keep (same : b.phase = a.phase) : a.phase = .load key := by
    rcases loaded with l | ⟨g, l⟩
    · exact same ▸ l
    · rw [same] at l; rw [l] at reading; cases reading
  cases trace with
  | blocked _ same => exact keep (by rw [same])
  | retry _ same => exact keep (by rw [same])
  | eof _ _ _ phase _ => rcases loaded with l | ⟨g, l⟩ <;> rw [phase] at l <;> cases l
  | data _ _ _ _ parsed =>
    cases parsed with
    | buffer _ same => exact keep (by rw [same])
    | reject _ _ phase _ => rcases loaded with l | ⟨g, l⟩ <;> rw [phase] at l <;> cases l
    | dispatch _ _ _ _ run =>
      rw [run] at loaded
      have before := dispatch_load_before loaded
      exact before

/-! ### The wire field -/

theorem readSuccessor_wire_core {h s w d u es c} (inv : Invariant installed h s w)
    (site : siteAt h s = .readFrame)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (reading : Receiving (monAt installed h).session.phase) (outcome : ReadOutcome ⟨s,d,u,es⟩ c)
    (kernel : ReadKernelFrame ⟨s,d,u,es⟩)
    (control : ReadControl u)
    (bss : ∀ a, Pid1BssAddress a → (a < c.args.arg2.toNat ∨ c.args.arg2.toNat + c.args.arg3.toNat ≤ a) →
      Control.gateByte u a = Control.gateByte s a)
    (headerRsp : ∀ {pre post : List Edge} {issued : Edge}, h = pre ++ issued :: post →
      Control.selected issued.before → issued.before.RIP.toNat = 0x400b79 →
      (issued.before.regValue .rsp).toNat = 0x44bfa0)
    (blocked : ∀ (ch : SessionFd) task entry wait, ch.call installed ⟨s,d,u,es⟩ c →
      u.external.task? pid1 = some task → task.phase = .blocked entry wait →
      Engine.syscallArguments entry.context = c.args ∧ wait.references.head? = some ch.ofd ∧
      ∃ file, u.external.openFiles.openFiles.get? ch.ofd = some file ∧
        installed.vsock.socketId file = some ch.socket ∧ installed.vsock.peer u file = some (3,5000)) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  let e : Edge := ⟨s,d,u,es⟩
  have hist := nonempty_at_wire_site inv (by rw [site]; intro eq; cases eq)
  have old := inv.endpoint.refined.wire hist
  obtain ⟨pre, issued, p, base, copied, ch, origin, pc, cur, fd, baseEq, ptr, len⟩ :=
    old.reading d u es c site call pid nr
  have region := read_region baseEq origin pc cur headerRsp
  have room := cur.remaining
  -- the classified read and its session trace
  have reply := outcome.replyData (monitorReadyIndex inv)
  obtain ⟨trace, _⟩ := read_reply_trace inv hist site reading call pid nr kernel.output
    (nsm_silent kernel.nsm) reply
  -- the kept buffer prefix
  have anchor : ∃ a, (Control.gateByte u a).isSome = true := by
    obtain ⟨t, found⟩ := task_of_bytesAt cur.buffer
    refine ⟨0x408000, ?_⟩
    rw [bss 0x408000 ⟨by decide, by decide⟩ (Or.inl (by have := region.low; omega))]
    exact inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)
  have buffer : bytesAt u base copied :=
    bytesAt_keep cur.buffer anchor fun i hi => bss _ (region.bss i (by omega)) (Or.inl (by omega))
  have keepCursor (same : (monAt installed (h ++ [e])).session = (monAt installed h).session) :
      ReadCursor installed (h ++ [e]) u p base copied :=
    ⟨by rw [same]; exact cur.pending, cur.remaining, buffer,
      fun t n hp => by rw [same]; exact cur.header t n hp⟩
  -- the site and the last wire call
  have enter : enterSite u = none := by
    cases control with
    | returned cut =>
      cases cut with
      | live _ rip _ => exact enterSite_readRet rip
      | parked away => exact enterSite_away away
    | blocked away => exact enterSite_away away
  have site' : siteAt (h ++ [e]) u = .readFrame := siteAt_snoc_of_enter (e := e) site enter
  have origin' : LastWireCall (h ++ [e]) pre issued installed.vsock :=
    origin.snoc e (fun _ ⟨i, run⟩ => absurd run (call_not_run call i)) (fun _ _ => kernel.output)
      (fun f => by cases f)
  have userPc : gateUser u → u.RIP.toNat = 0x4000d0 := by
    intro user
    cases control with
    | returned cut =>
      cases cut with
      | live _ rip _ => rw [rip]; rfl
      | parked away => exact (away user.1).elim
    | blocked away => exact (away user.1).elim
  have notWrites : ¬ (siteAt (h ++ [e]) u).writes := by
    rw [site']; simp [Site.writes]
  refine ⟨?readLoop, ?reading, ?prepared, ?sending, ?readWrapper, ?writeWrapper, ?returnedRead,
    ?returnedSend, ?record, ?attested⟩
  case readLoop =>
    intro header user mem
    rw [userPc user] at mem
    exact absurd mem (by cases header <;> decide)
  case reading =>
    intro d' u' es' c'
    try dsimp only
    intro _ call' pid' nr'
    cases control with
    | returned cut =>
      cases cut with
      | live user _ _ => exact (Successor.user_no_call user call' pid').elim
      | parked away found phase =>
        exact (no_pid1_call_unblocked away (fun t entry wait f ph => by
          rw [found] at f; cases f; rw [phase] at ph; cases ph) call' pid').elim
    | blocked away found park _ =>
      cases d' with
      | reply a =>
        obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl call'
        obtain ⟨_, _, current⟩ := Contracts.Attempt.ref_task ref
        exact (away (pid' ▸ current)).elim
      | resume tid a =>
        obtain ⟨who, task', entry', wait', found', phase', _, args', _⟩ :=
          Contracts.Attempt.call_resume rfl call'
        have tidEq : tid = pid1 := who.symm.trans pid'
        subst tidEq
        rw [found] at found'
        cases found'
        rw [park] at phase'
        cases phase'
        obtain ⟨argsEq, head, file, opened, sock, peer⟩ := blocked ch _ _ _ fd found park
        have same : (monAt installed (h ++ [e])).session = (monAt installed h).session := by
          have none := call_result_blocked (e := e) call pid found park
          cases trace with
          | blocked _ same => exact same
          | retry r _ => rw [none] at r; cases r
          | eof r => rw [none] at r; cases r
          | data r => rw [none] at r; cases r
        refine ⟨pre, issued, p, base, copied, ch, origin', pc, keepCursor same, ⟨?_, ?_, file, ?_, sock, peer⟩,
          baseEq, ?_, ?_⟩
        · rw [args', argsEq]; exact fd.1
        · simp [callFileId, found, Task.heldWait, park, head]
        · simpa [Edge.callFile, found, Task.heldWait, park, head] using opened
        · rw [args', argsEq]; exact ptr
        · rw [args', argsEq]; exact len
      | _ => simp [Edge.call] at call'
  case prepared =>
    intro user mem
    rw [userPc user] at mem
    exact absurd mem (by decide)
  case sending =>
    intro d' u' es' c'
    try dsimp only
    intro writes
    exact absurd writes notWrites
  case readWrapper =>
    intro user _ mem
    rw [userPc user] at mem
    exact absurd mem (by decide)
  case writeWrapper =>
    intro _ writes
    exact absurd writes notWrites
  case returnedRead =>
    intro user _ _
    have result := call_result_user (e := e) call pid user
    refine ⟨⟨h, [], pre, issued, e, c, (u.regValue .rax).toInt, p, base, copied, ch, rfl, origin', pc,
      call, pid, nr, result, rfl, fd, cur, ptr, len, ?_, ?_⟩⟩
    · intro positive
      obtain ⟨bs, copy, size, bound⟩ := reply.copy _ result positive
      refine ⟨bs, copy, size, by omega, ?_⟩
      have second : bytesAt u (base + copied.size) bs := by
        have nonneg : (u.regValue .rax).toInt ≥ 0 := by omega
        unfold bytesAt
        rw [← ptr, size]
        simpa [returnedBytes, result, pid, nonneg, guard, e] using copy
      exact Receive.bytesAt_append buffer second
    · intro m4
      rw [m4] at result
      apply keepCursor
      cases trace with
      | blocked r _ => rw [result] at r; cases r
      | retry _ same => exact same
      | eof r intr => rw [result] at r; cases r; exact absurd rfl intr
      | data r positive => rw [result] at r; cases r; exact absurd positive (by decide)
  case returnedSend =>
    intro _ writes
    exact absurd writes notWrites
  case record =>
    intro user lo _
    rw [userPc user] at lo
    exact absurd lo (by decide)
  case attested =>
    intro key _ loaded
    have before := phase_load_before reading trace loaded
    obtain ⟨atResponse, derived, scalarSize, scalar⟩ :=
      old.attested key (by rw [site]; simp) (Or.inl before)
    refine ⟨?_, ?_, scalarSize, ?_⟩
    · obtain ⟨pre0, e0, post0, raw, doc, split, mem, docEq, key0⟩ := atResponse
      exact ⟨pre0, e0, post0 ++ [e], raw, doc, by rw [split]; simp [e], mem, docEq, key0⟩
    · exact Contracts.Reply.sk_extends (Contracts.Reply.received_prefix installed h [e]).2.1 derived
    · refine bytesAt_keep scalar anchor fun i hi => bss _ ⟨by omega, by omega⟩ ?_
      rcases region.scalar with r | r
      · right; omega
      · left; omega

/-- PID 1's stack pointer at the header read (named premise;
`rsp_at_headerRead_of_archive`). -/
def HeaderReadRsp : Prop :=
  ∀ {h s w}, Invariant installed h s w → ∀ {pre post : List Edge} {issued : Edge},
    h = pre ++ issued :: post → Control.selected issued.before → issued.before.RIP.toNat = 0x400b79 →
    (issued.before.regValue .rsp).toNat = 0x44bfa0

/-- The wire field of `ReadSuccessor` from the named premises owned elsewhere, with
`readSuccessor_control` and `readSite_bssFrame` used by name. -/
theorem readSuccessor_wire_of (classified : ReadCallClassified) (phase : ReadSitePhase)
    (frame : ReadReplyFrame) (rsp : HeaderReadRsp) (session : ReadBlockedSession) :
    ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
      Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
      WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  intro h s w d u es c inv mi site step call pid nr
  exact readSuccessor_wire_core inv site call pid nr (phase inv mi site step call pid nr).1
    (classified inv mi site step call pid nr) (frame inv mi site step call pid nr)
    (readSuccessor_control inv mi site step call pid nr) (readSite_bssFrame inv mi site step call pid nr)
    (rsp inv) (session inv mi site step call pid nr)

end ProvableZdr.Gate.Proof.ReadParts
