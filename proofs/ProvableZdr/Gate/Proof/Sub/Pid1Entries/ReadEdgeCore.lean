import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameReadDefs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Fresh
import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Contracts.Wire.ReadFrameControl
import ProvableZdr.Gate.Contracts.Wire.ObservedRead
import ProvableZdr.Gate.Proof.ReceiveChunks

/-! # The edge of PID 1's wire read (`ReadEdge`)

A reply or resume edge of PID 1's `read` at the read site, for the walk of `Parts.lean`.

The kernel facts of that edge belong to the read tracks and stay explicit hypotheses, each
stated exactly as its owner states it:

* `ReadBssFrame`: `ReadParts.ReadBssFrame` (`Sub/ReadParts/MachineBss.lean`);
* `ReadSiteBuffer`: `ReadParts.readSite_buffer_bss`;
* `ReadSiteControl`: `ReadParts.readSuccessor_control`;
* `RspAtHeaderRead`: `Sub.Pid1Stack.rsp_at_headerRead_of_archive`;
* `ReadReplyFrame` (`Proof/ReadOutcome.lean`), used only for the NSM log. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire

/-! ### Read-site hypotheses -/

/-- `ReadParts.ReadBssFrame`. -/
def ReadBssFrame : Prop := ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s →
    siteAt h s = .readFrame → Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
    c.tid = pid1 → c.nr = 0 →
    (∀ a, Pid1BssAddress a → (a < c.args.arg2.toNat ∨ c.args.arg2.toNat + c.args.arg3.toNat ≤ a) →
        Control.gateByte u a = Control.gateByte s a) ∧
    (∀ off, (c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x5510dc ∨ 0x5510e0 ≤ c.args.arg2.toNat) →
        Receive.ModelFileReady s off → Receive.ModelFileReady u off)

/-- `ReadParts.readSite_buffer_bss`: where the read buffer lies. -/
def ReadSiteBuffer : Prop := ∀ {h s w d u es c}, Invariant installed h s w →
    siteAt h s = .readFrame → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    0 < c.args.arg3.toNat ∧ (∀ i < c.args.arg3.toNat, Pid1BssAddress (c.args.arg2.toNat + i)) ∧
    (c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x44bfb0 ∨
      (0x4510c0 ≤ c.args.arg2.toNat ∧ c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x5510d0))

/-- `ReadParts.readSuccessor_control`. -/
def ReadSiteControl : Prop := ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s →
    siteAt h s = .readFrame → Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
    c.tid = pid1 → c.nr = 0 → ReadControl u

/-- `Sub.Pid1Stack.rsp_at_headerRead_of_archive`. -/
def RspAtHeaderRead : Prop :=
  ∀ {h s w}, Invariant installed h s w → ∀ {pre post : List Edge} {issued : Edge},
    h = pre ++ issued :: post → Control.selected issued.before → issued.before.RIP.toNat = 0x400b79 →
    (issued.before.regValue .rsp).toNat = 0x44bfa0

/-! ### The monitor on a session read -/

local syntax "observationPrivate%" ident : term
local macro_rules
  | `(observationPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfold_observation " ident (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| unfold_observation $n:ident $[$loc]?) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))) $[$loc]?)

private theorem feed_fileBytes (a : Monitor) (inp : Input) :
    ((observationPrivate% feed) a inp).fileBytes = a.fileBytes := by
  unfold_observation feed
  dsimp only [Id.run, pure, bind]
  repeat' first
    | rfl
    | (unfold_observation modifyAttempt; split <;> rfl)
    | split

/-- A session read leaves the monitor's file counter alone, whatever it returns. -/
theorem observed_read_fileBytes {e : Edge} {c : Call} {ch : SessionFd} (a : Monitor)
    (fd : SessionFd.call ch installed e c) (call : e.call = some c) (parent : c.tid = pid1)
    (read : c.nr = 0) (quiet : e.events = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (observe installed a e).fileBytes = a.fileBytes := by
  obtain ⟨s,d,u,es⟩ := e
  change es = [] at quiet
  subst es
  obtain ⟨_,_,file,atFd,_,peer⟩ := fd
  have ns := nsm_silent (e := ⟨s,d,u,[]⟩) log
  unfold observe
  simp only [call, Option.bind_some, atFd, peer, ns, List.filterMap_nil, List.forIn'_nil,
    List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, parent, read,
    Id.run, bind, pure, forIn]
  simp
  repeat' first | rfl | exact feed_fileBytes _ _ | split

/-- A session read that has not returned leaves the monitor alone. -/
theorem observed_read_wait {e : Edge} {c : Call} {ch : SessionFd} (a : Monitor)
    (fd : SessionFd.call ch installed e c) (call : e.call = some c) (parent : c.tid = pid1)
    (read : c.nr = 0) (result : c.result = none) (quiet : e.events = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    observe installed a e = a := by
  obtain ⟨s,d,u,es⟩ := e
  change es = [] at quiet
  subst es
  obtain ⟨_,_,file,atFd,_,peer⟩ := fd
  have ns := nsm_silent (e := ⟨s,d,u,[]⟩) log
  unfold observe
  simp only [call, Option.bind_some, atFd, peer, ns, List.filterMap_nil, List.forIn'_nil,
    List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, parent, read, result,
    Id.run, bind, pure, forIn]
  simp

private theorem monAt_snoc (h : List Edge) (e : Edge) :
    monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
  simp [monAt, monitor, List.foldl_append]

/-- One wire input in a receiving phase is the same input fed after the pending bytes. -/
theorem wire_once (s : Session) (reading : Receiving s.phase) (part : ByteArray) :
    step s (.wire part) = step {s with pending := .empty} (.wire (s.pending ++ part)) := by
  obtain ⟨life,phase,buf,acts⟩ := s
  cases reading <;> unfold step <;>
    congr 1 <;> simp [ByteArray.empty_append]

/-! ### The call record and PID 1's phase after the edge -/

theorem call_value {e : Edge} {c : Call} (call : e.call = some c) :
    c.result = (Contracts.Attempt.callValue e.after c.tid).map BitVec.toInt := by
  rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩
  · obtain ⟨_, _, _, _, r⟩ := Contracts.Attempt.call_reply d call
    exact r
  · obtain ⟨_, _, _, _, _, _, _, _, r⟩ := Contracts.Attempt.call_resume d call
    exact r

/-- While PID 1 still holds its saved entry, its call has not returned. -/
theorem result_none_of_carries {e : Edge} {c : Call} {task : Task} {entry : SyscallEntry}
    (call : e.call = some c) (pid : c.tid = pid1)
    (found : e.after.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    c.result = none := by
  rw [call_value call, pid]
  unfold Contracts.Attempt.callValue
  rcases carries with ph | ⟨wait, ph⟩ | ⟨code, ph⟩ <;> simp [found, ph]

/-- A visible PID-1 context after the edge carries the call's result in `rax`. -/
theorem result_of_visible {e : Edge} {c : Call} {ctx : Machine.ThreadContext}
    (call : e.call = some c) (pid : c.tid = pid1)
    (visible : Control.scrubContext e.after = some ctx) :
    c.result = some (ctx.get .rax).toInt := by
  rw [call_value call, pid]
  unfold Control.scrubContext at visible
  unfold Contracts.Attempt.callValue
  cases found : e.after.external.task? pid1 with
  | none => simp [found] at visible
  | some task =>
    cases ph : task.phase <;> simp [found, ph] at visible ⊢
    all_goals first
      | (subst visible; rfl)
      | (by_cases cur : e.after.external.current = some pid1
         · simp [cur, guard] at visible
           rw [visible]
         · simp [cur, guard, failure, Alternative.failure] at visible)

/-! ### Registers of the completed entry, bytes -/

private theorem complete_r13 (entry : SyscallEntry) (v : BitVec 64) :
    (entry.complete v).get .r13 = entry.context.get .r13 := by
  simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
  exact Vector.getElem_set_ne _ _ (by decide)

private theorem complete_r12 (entry : SyscallEntry) (v : BitVec 64) :
    (entry.complete v).get .r12 = entry.context.get .r12 := by
  simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
  exact Vector.getElem_set_ne _ _ (by decide)

private theorem complete_r14 (entry : SyscallEntry) (v : BitVec 64) :
    (entry.complete v).get .r14 = entry.context.get .r14 := by
  simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
  exact Vector.getElem_set_ne _ _ (by decide)

private theorem complete_r15 (entry : SyscallEntry) (v : BitVec 64) :
    (entry.complete v).get .r15 = entry.context.get .r15 := by
  simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
  exact Vector.getElem_set_ne _ _ (by decide)

private theorem toNat_of_toInt_pos {v : BitVec 64} (pos : 0 < v.toInt) : v.toInt.toNat = v.toNat := by
  have h := BitVec.toInt_eq_toNat_cond v
  have lt := v.isLt
  split at h <;> omega

private theorem empty_of_size {A : ByteArray} (zero : A.size = 0) : A = ByteArray.empty :=
  ByteArray.ext (Array.eq_empty_of_size_eq_zero zero)

private theorem lead_size (t : UInt8) (n : Nat) : (ReadPart.body t n).lead.size = 8 := by
  simp [ReadPart.lead, be_size, show "ZG1".utf8ByteSize = 3 by decide]

private theorem append_right_of_size {a b c d : ByteArray} (eq : a ++ b = c ++ d)
    (size : a.size = c.size) : b = d := by
  have data := congrArg ByteArray.data eq
  rw [ByteArray.data_append, ByteArray.data_append] at data
  exact ByteArray.ext (Array.append_inj data size).2

/-- The bytes already in the buffer followed by the bytes the read returned. -/
private theorem joined_bytes {s u : KernelState} {base : Nat} {copied bs : ByteArray}
    (old : bytesAt s base copied) (new : bytesAt u (base + copied.size) bs)
    (kept : ∀ i < copied.size, Control.gateByte u (base + i) = Control.gateByte s (base + i)) :
    bytesAt u base (copied ++ bs) := by
  by_cases zero : copied.size = 0
  · obtain rfl := empty_of_size zero
    rw [ByteArray.empty_append]
    simpa using new
  · exact Receive.bytesAt_append (Receive.bytesAt_of_gateByte_eq old (by omega) kept) new

/-! ### The site after the edge -/

private theorem enterSite_none_of_control {u : KernelState} (ctl : ReadControl u) :
    enterSite u = none := by
  cases ctl with
  | returned cut =>
    cases cut with
    | live user pc _ =>
      unfold enterSite
      rw [pc]
      split <;> rfl
    | parked away _ _ _ _ =>
      unfold enterSite
      simp [away]
  | blocked away _ _ _ =>
    unfold enterSite
    simp [away]

private theorem siteAt_snoc_of_none {h : List Edge} {e : Edge} {u : KernelState}
    (site : siteAt h e.before = .readFrame) (clear : enterSite u = none) :
    siteAt (h ++ [e]) u = .readFrame := by
  unfold siteAt at site ⊢
  rw [clear]
  simpa [List.foldl_append] using site

/-! ### The read edge -/

/-- An edge whose call returned no bytes adds nothing to the bytes read from the session
socket. -/
theorem rxc_none_of_returned {e : Edge} {c : Call} (call : e.call = some c)
    (absent : returnedBytes e c c.args.arg2 = none) : Contracts.Reply.rxc installed e = none := by
  cases found : Contracts.Reply.rxc installed e with
  | none => rfl
  | some bs =>
    obtain ⟨c', _, hc, _, _, _, _, hb⟩ := Contracts.Reply.rxc_some found
    obtain rfl : c = c' := Option.some.inj (call.symm.trans hc)
    rw [absent] at hb
    cases hb

/-- `ReadEdge`, from the kernel facts of PID 1's read at the read site. `classified` is
`readCallClassified`, taken as an explicit premise to keep this module independent of the full
machine-history assembly. -/
theorem readEdgeAt_of {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (classified : ∀ {c}, siteAt h s = .readFrame → (Edge.mk s d u es).call = some c →
      c.tid = pid1 → c.nr = 0 → ReadOutcome ⟨s,d,u,es⟩ c)
    (nsm : ∀ {c}, siteAt h s = .readFrame → (Edge.mk s d u es).call = some c →
      c.tid = pid1 → c.nr = 0 → u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (control : ∀ {c}, siteAt h s = .readFrame → (Edge.mk s d u es).call = some c →
      c.tid = pid1 → c.nr = 0 → ReadControl u)
    (bss : ∀ {c}, siteAt h s = .readFrame → (Edge.mk s d u es).call = some c →
      c.tid = pid1 → c.nr = 0 →
      (∀ a, Pid1BssAddress a → (a < c.args.arg2.toNat ∨ c.args.arg2.toNat + c.args.arg3.toNat ≤ a) →
        Control.gateByte u a = Control.gateByte s a) ∧
      (∀ off, (c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x5510dc ∨ 0x5510e0 ≤ c.args.arg2.toNat) →
        Receive.ModelFileReady s off → Receive.ModelFileReady u off))
    (buffer : ∀ {c}, siteAt h s = .readFrame → (Edge.mk s d u es).call = some c →
      c.tid = pid1 → c.nr = 0 →
      0 < c.args.arg3.toNat ∧ (∀ j < c.args.arg3.toNat, Pid1BssAddress (c.args.arg2.toNat + j)) ∧
      (c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x44bfb0 ∨
        (0x4510c0 ≤ c.args.arg2.toNat ∧ c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x5510d0)))
    (rsp : ∀ {pre post : List Edge} {issued : Edge}, h = pre ++ issued :: post →
      Control.selected issued.before → issued.before.RIP.toNat = 0x400b79 →
      (issued.before.regValue .rsp).toNat = 0x44bfa0) : ReadEdgeAt h s d u es := by
  intro c task entry h0 s0 w0 call pid nr found carries trail
  have site := trail.site
  have nonempty := nonempty_at_wire_site inv (by rw [site]; decide)
  obtain ⟨pre, issued, p, base, copied, ch, last, issuedPc, cursor, fd, baseEq, arg2, arg3⟩ :=
    (inv.endpoint.refined.wire nonempty).reading d u es c site call pid nr
  have outcome := classified site call pid nr
  have quiet : es = [] := outcome.empty
  have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
    nsm site call pid nr
  have ctl := control site call pid nr
  obtain ⟨bytesKept, filesKept⟩ := bss site call pid nr
  obtain ⟨_, _, place⟩ := buffer site call pid nr
  -- the monitor across the edge
  have fileBytes : (monAt installed (h ++ [⟨s, d, u, es⟩])).fileBytes = (monAt installed h).fileBytes := by
    rw [monAt_snoc]
    exact observed_read_fileBytes _ fd call pid nr quiet log
  have waitSame : c.result = none →
      (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session := by
    intro none
    rw [monAt_snoc, observed_read_wait _ fd call pid nr none quiet log]
  have retrySame : c.result = some (-4) →
      (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session := by
    intro retry
    rw [monAt_snoc, observed_read_retry _ fd call pid nr retry quiet log]
  have recv0 : Receiving (monAt installed h0).session.phase := by
    have stored := trail.since.record
    generalize (monAt installed h0).session.phase = ph at stored
    cases ph <;> first | constructor | exact False.elim stored
  have recvOf : ∀ A, Buffered h0 h A → Receiving (monAt installed h).session.phase := by
    intro A buf
    rw [buf.1]
    exact recv0
  -- the bytes read across the edge
  have silentReads : returnedBytes ⟨s, d, u, es⟩ c c.args.arg2 = none →
      Contracts.Reply.readsOf installed (h ++ [⟨s, d, u, es⟩]) =
        Contracts.Reply.readsOf installed h :=
    fun none => reads_snoc_none (rxc_none_of_returned call none)
  have waitReads : c.result = none →
      Contracts.Reply.readsOf installed (h ++ [⟨s, d, u, es⟩]) =
        Contracts.Reply.readsOf installed h :=
    fun none => silentReads (by unfold returnedBytes; rw [none]; rfl)
  have retryReads : c.result = some (-4) →
      Contracts.Reply.readsOf installed (h ++ [⟨s, d, u, es⟩]) =
        Contracts.Reply.readsOf installed h :=
    fun retry => silentReads (by unfold returnedBytes; rw [retry]; rfl)
  have dataReads : ∀ {bs : ByteArray}, returnedBytes ⟨s, d, u, es⟩ c c.args.arg2 = some bs →
      Contracts.Reply.readsOf installed (h ++ [⟨s, d, u, es⟩]) =
        Contracts.Reply.readsOf installed h ++ bs := by
    intro bs copy
    obtain ⟨_, _, file, atFd, _, peer⟩ := fd
    rw [Contracts.Reply.readsOf_snoc, Contracts.Reply.rxc_of_obs call (by simp [pid])
      (by simp [nr]) (by simp [call, atFd, peer]) copy]
    rfl
  -- the trail
  have trail' : Trail h0 s0 w0 (h ++ [⟨s, d, u, es⟩]) u := by
    refine ⟨⟨trail.since.inv0, trail.since.sel0, trail.since.pc0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
      trail.fresh⟩
    · obtain ⟨rest, split, silent⟩ := trail.since.tail
      refine ⟨rest ++ [⟨s, d, u, es⟩], by rw [split, List.append_assoc], ?_⟩
      intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact silent x old
      · obtain rfl := List.mem_singleton.mp new
        exact outcome.output
    · intro a st
      refine (bytesKept a ?_ ?_).trans (trail.since.static a st)
      · unfold Static at st
        exact ⟨by omega, by omega⟩
      · unfold Static at st
        omega
    · intro off ready
      exact filesKept off (.inl (by omega)) (trail.since.files off ready)
    · exact fileBytes.trans trail.since.fileBytes
    · rw [monAt_snoc]
      exact FreshActive.read fd call pid nr quiet log trail.since.fresh
    · exact siteAt_snoc_of_none (e := ⟨s, d, u, es⟩) site (enterSite_none_of_control ctl)
    · rw [outstandingChild_snoc, trail.noChild]
      simp [childAfter, call, pid, nr]
  refine ⟨trail', ?_, ?_⟩
  · -- a header read
    rintro ⟨A, buf, short, count⟩
    have recv := recvOf A buf
    have pend : A = p.lead ++ copied := by
      have := cursor.pending
      rw [buf.1] at this
      exact this
    cases p with
    | body t n =>
      have sizes := congrArg ByteArray.size pend
      rw [ByteArray.size_append, lead_size] at sizes
      omega
    | header =>
      have same : copied = A := (pend.trans (ByteArray.empty_append ..)).symm
      have old : bytesAt s base A := same ▸ cursor.buffer
      have at2 : c.args.arg2.toNat = base + A.size := same ▸ arg2
      obtain ⟨rest, split, user, _⟩ := last
      have top := rsp split user issuedPc
      change base = (issued.before.regValue .rsp).toNat + 8 at baseEq
      have baseVal : base = 0x44bfa8 := by omega
      refine ⟨?_, ?_⟩
      · intro task' found' carries'
        have none := result_none_of_carries (e := ⟨s, d, u, es⟩) call pid found' carries'
        exact ⟨A, ⟨(waitSame none).trans buf.1, (waitReads none).trans buf.2⟩, short, count⟩
      · intro v visible
        have res := result_of_visible (e := ⟨s, d, u, es⟩) call pid visible
        rw [Contracts.Attempt.complete_rax] at res
        refine ⟨A, short, by rw [complete_r13]; exact count, ?_, ?_⟩
        · intro eintr
          rw [Contracts.Attempt.complete_rax] at eintr
          refine ⟨⟨(retrySame (by rw [res, eintr])).trans buf.1,
            (retryReads (by rw [res, eintr])).trans buf.2⟩, fun nonzero => ?_⟩
          rw [← baseVal]
          exact Receive.bytesAt_of_gateByte_eq old nonzero
            fun i hi => bytesKept _ ⟨by omega, by omega⟩ (.inl (by omega))
        · intro positive
          rw [Contracts.Attempt.complete_rax] at positive ⊢
          cases outcome with
          | @data n bs result pos copy size bound _ =>
            obtain rfl : n = v.toInt := Option.some.inj (result.symm.trans res)
            refine ⟨bs, size.trans (toNat_of_toInt_pos positive), ?_, ?_⟩
            · refine ⟨?_, by rw [dataReads copy, buf.2, ByteArray.append_assoc]⟩
              rw [reached_read_bytes inv nonempty site call pid nr result pos copy recv quiet log, buf.1]
              exact wire_once {(monAt installed h0).session with pending := A} recv0 bs
            · have new : bytesAt u (base + A.size) bs := by
                have := Receive.returned_body_bytes (e := ⟨s, d, u, es⟩) pid copy
                rwa [at2] at this
              rw [← baseVal]
              refine joined_bytes old new fun i hi => bytesKept _ ⟨by omega, by omega⟩ (.inl (by omega))
          | @ended n result nonpos _ =>
            obtain rfl : n = v.toInt := Option.some.inj (result.symm.trans res)
            omega
          | waiting result _ =>
            rw [result] at res
            cases res
  · -- a body read
    rintro ⟨t, n, cp, buf, okLen, small, room, r12, r14, r15⟩
    have recv := recvOf _ buf
    have pend : (ReadPart.body t n).lead ++ cp = p.lead ++ copied := by
      have := cursor.pending
      rw [buf.1] at this
      exact this
    cases p with
    | header =>
      have sizes := congrArg ByteArray.size pend
      have rem := cursor.remaining
      change copied.size < 8 at rem
      rw [ByteArray.size_append, lead_size, ByteArray.size_append] at sizes
      change 8 + cp.size = ByteArray.empty.size + copied.size at sizes
      simp at sizes
      omega
    | body t' n' =>
      have same : copied = cp := (append_right_of_size pend (by rw [lead_size, lead_size])).symm
      have old : bytesAt s base cp := same ▸ cursor.buffer
      have at2 : c.args.arg2.toNat = base + cp.size := same ▸ arg2
      change base = 0x4510c0 at baseEq
      refine ⟨?_, ?_⟩
      · intro task' found' carries'
        have none := result_none_of_carries (e := ⟨s, d, u, es⟩) call pid found' carries'
        exact ⟨t, n, cp, ⟨(waitSame none).trans buf.1, (waitReads none).trans buf.2⟩, okLen, small,
          room, r12, r14, r15⟩
      · intro v visible
        have res := result_of_visible (e := ⟨s, d, u, es⟩) call pid visible
        rw [Contracts.Attempt.complete_rax] at res
        refine ⟨t, n, cp, okLen, small, room, by rw [complete_r12]; exact r12,
          by rw [complete_r14]; exact r14, by rw [complete_r15]; exact r15, ?_, ?_⟩
        · intro eintr
          rw [Contracts.Attempt.complete_rax] at eintr
          refine ⟨⟨(retrySame (by rw [res, eintr])).trans buf.1,
            (retryReads (by rw [res, eintr])).trans buf.2⟩, fun nonzero => ?_⟩
          rw [← baseEq]
          exact Receive.bytesAt_of_gateByte_eq old nonzero
            fun i hi => bytesKept _ ⟨by omega, by omega⟩ (.inl (by omega))
        · intro positive
          rw [Contracts.Attempt.complete_rax] at positive ⊢
          cases outcome with
          | @data n bs result pos copy size bound _ =>
            obtain rfl : n = v.toInt := Option.some.inj (result.symm.trans res)
            refine ⟨bs, size.trans (toNat_of_toInt_pos positive), ?_, ?_⟩
            · refine ⟨?_, by
                rw [dataReads copy, buf.2, ByteArray.append_assoc, ByteArray.append_assoc]⟩
              rw [reached_read_bytes inv nonempty site call pid nr result pos copy recv quiet log, buf.1]
              have once := wire_once
                {(monAt installed h0).session with pending := (ReadPart.body t n).lead ++ cp} recv0 bs
              rw [ByteArray.append_assoc] at once
              exact once
            · have new : bytesAt u (base + cp.size) bs := by
                have := Receive.returned_body_bytes (e := ⟨s, d, u, es⟩) pid copy
                rwa [at2] at this
              rw [← baseEq]
              refine joined_bytes old new fun i hi => bytesKept _ ⟨by omega, by omega⟩ (.inl (by omega))
          | @ended n result nonpos _ =>
            obtain rfl : n = v.toInt := Option.some.inj (result.symm.trans res)
            omega
          | waiting result _ =>
            rw [result] at res
            cases res

theorem readEdge_of (classified : ReadCallClassified) (frame : ReadReplyFrame)
    (control : ReadSiteControl) (bss : ReadBssFrame) (buffer : ReadSiteBuffer)
    (rsp : RspAtHeaderRead) : ReadEdge := by
  intro h s w d u es c task entry h0 s0 w0 inv mi step
  exact readEdgeAt_of inv mi step (fun site => classified inv mi site step)
    (fun site call pid nr => (frame inv mi site step call pid nr).nsm)
    (fun site => control inv mi site step) (fun site => bss inv mi site step)
    (fun site => buffer inv site) (fun split => rsp inv split)

end ProvableZdr.Gate.Proof.Pid1Entries
