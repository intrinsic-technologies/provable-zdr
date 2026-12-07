import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtFrame
import ProvableZdr.Gate.Contracts.Receive.WeightsControl

/-! # The model file at the record point: the monitor in the WEIGHTS site

The three edges of the WEIGHTS site that can change the monitor's phase:

* the WEIGHTS frame (`marker_phase`): at the site's entry `0x400da8` the phase is not a WEIGHTS
  phase. The frame was dispatched in `.weights kw keys j`; the monitor writes (`.writing`) or
  refuses (`.sending`);
* PID 1's chunk `write` (`pending_edge`): a failed write refuses the load, a short write keeps
  `.writing`, and a write that completes a chunk that is not the last enters
  `.weights kw keys (j + 1)` with PID 1 at the wrapper's RET and the model file at the next
  chunk's offset;
* PID 1's final `close` (`pending_edge`): the monitor sends the ready frame or refuses.

The monitor computations for the refused write and for the close are those of
`WeightsReplyKernel.lean`, whose private steps are restated here. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census
open Contracts.Wire Contracts.Reply
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def advance_def drain_def emit_def sendFrame_def)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

local syntax "sessionPrivate%" ident : term
local macro_rules
  | `(sessionPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfold_session " ident (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| unfold_session $n:ident $[$loc]?) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))) $[$loc]?)

/-! ### The WEIGHTS frame -/

private theorem body_extract (f : Frame) :
    f.encode.extract 8 (8 + f.body.size) = f.body := by
  have hLead : ("ZG1".toUTF8.push f.kind ++ Hpke.be 4 f.body.size).size = 8 := by
    simp [ByteArray.size_append, be_size, show "ZG1".utf8ByteSize = 3 by decide]
  unfold Frame.encode
  exact ByteArray.extract_append_eq_right hLead.symm (by rw [hLead])

/-- A WEIGHTS frame of the expected length, dispatched in `.weights kw keys j`: the monitor writes
the chunk or refuses the load. -/
theorem frame_phase (sess : Session) {kw : ByteArray} {keys : Keys} {j : Nat} {chunk : ByteArray}
    (hPhase : sess.phase = .weights kw keys j) (hSize : chunk.size = chunkSize j + 16) :
    (Spec.Gate.step {sess with pending := .empty} (.wire (Frame.mk 3 chunk).encode)).phase =
        .writing kw keys j ∨
      (Spec.Gate.step {sess with pending := .empty} (.wire (Frame.mk 3 chunk).encode)).phase =
        .sending fail .paused := by
  cases hOpen : openChunk kw j chunk with
  | some plain =>
    exact .inl (Receive.step_weights_frame sess kw keys j chunk plain hPhase hSize hOpen).1
  | none =>
    have hSmall : chunk.size < 2^32 := by
      rw [hSize]; unfold chunkSize; split <;> decide
    have hEncSize : (Frame.mk 3 chunk).encode.size = 8 + (chunkSize j + 16) := by
      rw [wire_size, hSize]
    obtain ⟨hMagic, hTag, hLen, _⟩ := encoded_fields (Frame.mk 3 chunk) hSmall
    have hBodyEq : (Frame.mk 3 chunk).encode.extract 8 (8 + (chunkSize j + 16)) = chunk := by
      rw [← hSize]; exact body_extract ⟨3, chunk⟩
    unfold Spec.Gate.step
    have hAdv : (sessionPrivate% advance) {sess with pending := .empty}
        (.wire (Frame.mk 3 chunk).encode) = {sess with pending := (Frame.mk 3 chunk).encode} := by
      unfold_session advance; rw [hPhase]; simp [ByteArray.empty_append]
    rw [hAdv]
    dsimp only
    have hFuelPos : 0 < (Frame.mk 3 chunk).encode.size / 8 := by
      rw [hEncSize]; omega
    generalize hFuel : (Frame.mk 3 chunk).encode.size / 8 = fuel at hFuelPos ⊢
    unfold_session drain
    have hRead : (sessionPrivate% reading) sess.phase = true := by rw [hPhase]; rfl
    have hTagVal : (Frame.mk 3 chunk).encode[3]! = 3 := hTag
    have hLenVal : Hpke.fromBE ((Frame.mk 3 chunk).encode.extract 4 8) = chunkSize j + 16 :=
      hLen.trans hSize
    have hOk : lengthOk sess.phase 3 (chunkSize j + 16) = true := by
      rw [hPhase]; simp [lengthOk]
    simp only [Id.run, pure, hRead, Bool.not_true, Bool.false_or, hEncSize,
      show ¬ (8 + (chunkSize j + 16) < 8) by omega, decide_false, ↓reduceIte, hMagic,
      bne_self_eq_false, hTagVal, hLenVal, hOk,
      show ¬ (8 + (chunkSize j + 16) < 8 + (chunkSize j + 16)) by omega, hBodyEq]
    unfold_session dispatch
    rw [hPhase]; simp only [hOpen]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hFuelPos)
    rw [hk]
    unfold_session rejectLoad; unfold_session sendFrame; unfold_session emit
    unfold_session drain
    have hNr : (sessionPrivate% reading) (.sending fail .paused) = false := rfl
    simp only [Id.run, pure, hNr]
    exact .inr rfl

/-- After a WEIGHTS frame's arrival the monitor writes a chunk or has refused the load. -/
theorem marker_phases_at {h s} (arr : Arrival 3 2 h s) :
    (∃ kw keys j, (monAt installed h).session.phase = .writing kw keys j) ∨
      (monAt installed h).session.phase = .sending fail .paused := by
  obtain ⟨h0, s0, w0, chunk, since, valid, session, _, _, state⟩ := arr
  have state0 : Control.gateByte s0 0x5510e0 = some 2 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  obtain ⟨kw0, keys0, j0, phase0, _, _, _, _⟩ := record_weights since.record state0
  have size : chunk.size = chunkSize j0 + 16 := by
    rw [phase0] at valid
    simpa [lengthOk] using valid
  rw [session]
  rcases frame_phase _ phase0 size with writing | refused
  · exact .inl ⟨kw0, keys0, j0, writing⟩
  · exact .inr refused

/-- After a WEIGHTS frame's arrival the monitor is not in a WEIGHTS phase. -/
theorem marker_phase_at {h s} (arr : Arrival 3 2 h s) (kw : ByteArray) (keys : Keys) (j : Nat) :
    (monAt installed h).session.phase ≠ .weights kw keys j := by
  rcases marker_phases_at arr with ⟨kw0, keys0, j0, writing⟩ | refused
  · rw [writing]; intro eq; cases eq
  · rw [refused]; intro eq; cases eq

/-- After a refused load the monitor has no active request attempt. -/
theorem refused_idle {h : List Edge}
    (phase : (monAt installed h).session.phase = .sending fail .paused) :
    (monAt installed h).active = none := by
  cases act : (monAt installed h).active with
  | none => rfl
  | some idx =>
    obtain ⟨q, _, ok⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active idx act
    change Contracts.Attempt.PhaseOk (monAt installed h).session.phase q at ok
    rw [phase] at ok
    exact absurd ok.1 (by decide)

/-- After a WEIGHTS frame's arrival no child is outstanding. -/
theorem marker_noChild_at {h s w} (inv : Invariant installed h s w) (arr : Arrival 3 2 h s) :
    outstandingChild h = none := by
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
  unfold Launch.activeChild
  rcases marker_phases_at arr with ⟨kw, keys, j, writing⟩ | refused
  · rw [Receive.writing_idle writing]; rfl
  · rw [refused_idle refused]; rfl

/-- At the site's entry `0x400da8` no child is outstanding. -/
theorem marker_noChild (arrival : WeightsArrival) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x400da8) : outstandingChild h = none :=
  marker_noChild_at inv (arrival inv sel pc)

/-! ### The monitor at PID 1's file results -/

private theorem file7_peer_none {s : KernelState} {f : OpenFile} (target : f.target = .file 7) :
    installed.vsock.peer s f = none := by
  simp [installed, vsockAPI, target, KernelData.socketForTarget?]

private theorem writing_step {s : Session} {kw keys j}
    (phase : s.phase = .writing kw keys j) (short : s.pending.size < 8) (ok : Bool) :
    Spec.Gate.step s (.fileResult ok) =
      if ok then
        if j + 1 < chunkCount then {s with phase := .weights kw keys (j + 1)}
        else match sealReady keys with
          | some f => {s with phase := .sending f (.ready keys 0), actions := s.actions.push (.send f)}
          | none => {s with phase := .sending fail .paused, actions := s.actions.push (.send fail)}
      else
        {s with phase := .sending fail .paused, actions := s.actions.push (.send fail)} := by
  rcases s with ⟨life, ph, pending, actions⟩
  cases phase
  unfold Spec.Gate.step
  cases ok
  · simp only [advance_def, Receive.rejectLoad_def, sendFrame_def, emit_def, Bool.false_eq_true,
      ↓reduceIte]
    exact Receive.drain_short _ short
  · simp only [advance_def, ↓reduceIte]
    split
    · exact Receive.drain_short _ short
    · cases hseal : sealReady keys with
      | none =>
        simp only [Receive.rejectLoad_def, sendFrame_def, emit_def]
        exact Receive.drain_short _ short
      | some f =>
        simp only [sendFrame_def, emit_def]
        exact Receive.drain_short _ short

private theorem writing_feed {a : Monitor} {kw keys j}
    (phase : a.session.phase = .writing kw keys j) (short : a.session.pending.size < 8)
    (ok : Bool) :
    Feed a (.fileResult ok) = {a with session := Spec.Gate.step a.session (.fileResult ok)} := by
  rw [feed_def]
  have next := writing_step phase short ok
  cases ok
  · simp [Id.run, phase, next]; rfl
  · by_cases hlt : j + 1 < chunkCount
    · simp [Id.run, phase, next, hlt]; rfl
    · cases hseal : sealReady keys <;> simp [Id.run, phase, next, hlt, hseal] <;> rfl

private theorem close_observe {a : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys j}
    {f : OpenFile}
    (phase : a.session.phase = .writing kw keys j) (idle : a.active = none)
    (out : e.events.filterMap installed.vsock.output = [])
    (nsm : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 3)
    (opened : e.callFile c = some f) (target : f.target = .file 7)
    (lastChunk : j + 1 = chunkCount) (fullBytes : a.fileBytes = chunkSize j)
    (result : c.result = some n) :
    observe installed a e = Feed {a with fileBytes := 0} (.fileResult (n == 0)) := by
  have peerNone : installed.vsock.peer e.before f = none := file7_peer_none target
  unfold observe
  simp only [Id.run, out, nsm, call, pid, nr, result]
  simp [fileStep_def, phase, opened, target, peerNone, nr, lastChunk, fullBytes, idle]
  rfl

/-- After PID 1's final `close` in `.writing` the monitor is not in a WEIGHTS phase. -/
theorem close_phase {h : List Edge} {e : Edge} {c : Call} {n : Int} {kw keys j} {f : OpenFile}
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (idle : (monAt installed h).active = none)
    (short : (monAt installed h).session.pending.size < 8)
    (out : e.events.filterMap installed.vsock.output = [])
    (nsm : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 3)
    (opened : e.callFile c = some f) (target : f.target = .file 7)
    (lastChunk : j + 1 = chunkCount) (fullBytes : (monAt installed h).fileBytes = chunkSize j)
    (result : c.result = some n) (kw' : ByteArray) (keys' : Keys) (j' : Nat) :
    (monAt installed (h ++ [e])).session.phase ≠ .weights kw' keys' j' := by
  have fold : monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
    simp only [monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hobs := close_observe (a := monAt installed h) phase idle out nsm call pid nr opened target
    lastChunk fullBytes result
  rw [fold, hobs, writing_feed (a := {monAt installed h with fileBytes := 0}) phase short (n == 0),
    writing_step phase short (n == 0)]
  have notLt : ¬ (j + 1 < chunkCount) := by omega
  cases (n == 0)
  · intro eq; cases eq
  · simp only [ite_true, notLt, ite_false]
    cases sealReady keys <;> (intro eq; cases eq)

/-! ### Facts of a reply edge -/

/-- The call of a reply to PID 1's pending system call. -/
theorem reply_call {s u : KernelState} {answers es} {task : Task} {entry : SyscallEntry}
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧
      c.tid = pid1 ∧ c.nr = (Engine.syscallNumber entry.context).toNat ∧
      c.args = Engine.syscallArguments entry.context := by
  obtain ⟨caller, hpend, _, entryEq⟩ := pendingSyscall?_of cur found phaseS
  cases hc : (Edge.mk s (.reply answers) u es).call with
  | none => simp [Edge.call, cur, hpend] at hc
  | some c =>
    have hEq := Option.some.inj (by simpa [Edge.call, cur, hpend] using hc)
    subst hEq
    exact ⟨_, rfl, rfl, by simp [entryEq], by simp [entryEq]⟩

/-- The result of a reply that leaves PID 1 selected is its `rax`. -/
theorem reply_result {s u : KernelState} {answers es c}
    (cur : s.external.current = some pid1)
    {caller : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some caller)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (selU : Control.selected u) :
    c.result = some (u.regValue .rax).toInt := by
  have user := selU.2
  cases ht : u.external.task? pid1 with
  | none => rw [ht] at user; cases user
  | some t =>
    rw [ht] at user
    have pu : t.phase = .user := by
      change t.phase.isUser = true at user
      cases hp : t.phase <;> simp [hp, Task.Phase.isUser] at user ⊢
    unfold Edge.call at call
    simp only [cur, pending, ht, pu, bind, Option.bind, pure] at call
    cases Option.some.inj call
    rfl

/-- At the WEIGHTS site the NSM sees nothing. -/
theorem nsm_of_post {h s w d u es} (step : Engine.step P s d = .next u es)
    (post : GatePost .weights h s w d) : installed.nsm.observe ⟨s, d, u, es⟩ = ([], []) := by
  simp only [GatePost, step] at post
  obtain ⟨_, _, _, attest⟩ := post
  have noReq : (installed.nsm.observe ⟨s, d, u, es⟩).1 = [] :=
    Classical.byContradiction fun ne => by cases attest ne
  let e : Edge := ⟨s, d, u, es⟩
  let reqs := (e.after.external.drivers.nsmRequests.extract e.before.external.drivers.nsmRequests.size
    e.after.external.drivers.nsmRequests.size).toList.map octets
  change reqs = [] at noReq
  apply Prod.ext noReq
  change (Option.bind (guard (!reqs.isEmpty) : Option Unit) _).toList = []
  rw [noReq]
  rfl

private theorem stored_little {w : BitVec 32} {fd : Nat} (eq : w.toNat = fd) :
    storedByte w 0 = UInt8.ofNat (fd % 256) ∧ storedByte w 1 = UInt8.ofNat (fd / 256 % 256) ∧
    storedByte w 2 = UInt8.ofNat (fd / 65536 % 256) ∧
    storedByte w 3 = UInt8.ofNat (fd / 16777216 % 256) := by
  subst eq
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp
     simp only [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.reduceMul,
       Nat.reducePow]
     omega)

/-- The descriptor's four stored bytes are its little-endian encoding. -/
theorem fd_bytes {h u} (m : Control.MachineControl h u) (sel : Control.selected u) {fd : Nat}
    (small : fd ≤ 0x7fffffff)
    (bytes : ∀ k < 4, Control.gateByte u (0x5510dc + k) = some (storedByte (BitVec.ofNat 32 fd) k)) :
    bytesAt u 0x5510dc (littleBytes 4 fd) := by
  have word : (BitVec.ofNat 32 fd).toNat = fd := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))
  obtain ⟨b0, b1, b2, b3⟩ := stored_little word
  rw [Receive.littleBytes4_eq]
  apply Receive.bytesAt_of_gateBytes m sel
  intro k
  obtain ⟨k, lt⟩ := k
  have lt4 : k < 4 := lt
  have which : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases which with rfl | rfl | rfl | rfl
  · exact (bytes 0 (by decide)).trans (congrArg some b0)
  · exact (bytes 1 (by decide)).trans (congrArg some b1)
  · exact (bytes 2 (by decide)).trans (congrArg some b2)
  · exact (bytes 3 (by decide)).trans (congrArg some b3)

private theorem chunkSize_pos (j : Nat) : 0 < chunkSize j ∧ chunkSize j < 2 ^ 64 := by
  unfold chunkSize; split <;> decide

private theorem chunkSize_full {j : Nat} (lt : j + 1 < chunkCount) : chunkSize j = chunkSize 0 := by
  have ne : (j + 1 == chunkCount) = false := by
    apply beq_false_of_ne; omega
  simp only [chunkSize, ne, Bool.false_eq_true, ↓reduceIte]
  decide

/-! ### PID 1's pending write or close -/

/-- An edge from PID 1's pending chunk write or final close that leaves a WEIGHTS phase: a write
that completed a chunk that is not the last, with PID 1 at the wrapper's RET and the model file
at the next chunk's offset. -/
theorem pending_edge
    {h s w d u es v} (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u v) (mi : MachineInv s) (miU : MachineInv u)
    (step : Engine.step P s d = .next u es) (site : siteAt h s = .weights)
    (pend : Receive.WeightsWritePending h s ∨ Receive.WeightsClosePending h s)
    {kw keys j} (phase : (monAt installed (h ++ [⟨s, d, u, es⟩])).session.phase = .weights kw keys j) :
    Control.selected u ∧ u.RIP = 0x400170 ∧ Receive.ModelFileReady u (j * chunkSize 0) := by
  rcases pend with
    ⟨kw0, keys0, j0, fd, opened0, plain, fb, task, entry, md, sz, ps, jBound, fdBound, target7,
      writable, plainSize, fbLt, curS, found, phaseS, setupS, procReady, domNone, fromIssue, nr1,
      arg1, arg2, arg3, fdBytes, plainAt, hfd, hmd, hfw, hst, mPhase, mBack, mBytes⟩ |
    ⟨kw0, keys0, j0, fd, opened0, task, entry, md, sz, ps, lastChunk, fdBound, target7, curS, found,
      phaseS, setupS, procReady, domNone, fromIssue, nr3, arg1, hfd, hmd, hfw, hst, mPhase, mFull⟩
  · -- the chunk write
    cases d with
    | reply answers =>
      obtain ⟨c, call, cPid, cNr, cArgs⟩ :=
        reply_call (u := u) (es := es) (answers := answers) curS found phaseS
      have gsite : gateSite h s (.reply answers) = .weights := by
        simp [gateSite, actor, curS, site]
      have nr : c.nr = 1 := by rw [cNr, nr1]; decide
      obtain ⟨post, esNil, selU, uRIP, bytes, _, out⟩ :=
        Receive.weights_write_reply_post_at inv mi miU step gsite call cPid nr found phaseS
          setupS procReady fromIssue domNone jBound plainSize fbLt fdBound (cArgs.symm ▸ arg1)
          (cArgs.symm ▸ arg2) (cArgs.symm ▸ arg3) hfd target7 writable rfl hmd hfw hst plainAt
          mPhase mBack mBytes
      rcases out with ⟨neg, ne4⟩ |
        ⟨n, md', sz', ps', nPos, nLe, rax, hmd', hfw', hst', hfd', _, mon⟩
      · -- a failed write refuses the load
        exfalso
        obtain ⟨caller, pending, _, _⟩ := pendingSyscall?_of curS found phaseS
        have fd32 : (c.args.arg1.setWidth 32).toNat = fd := by
          rw [cArgs, arg1]; simp [BitVec.toNat_ofNat]; omega
        have opened : (Edge.mk s (.reply answers) u es).callFile c =
            some {opened0 with offset := j0 * chunkSize 0 + fb} := by
          change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = _
          rw [cPid, fd32]; exact hfd
        have nz : c.args.arg3 ≠ 0 := by
          rw [cArgs, arg3]
          intro zero
          have val : (BitVec.ofNat 64 (chunkSize j0 - fb)).toNat = 0 := by rw [zero]; rfl
          have bound := chunkSize_pos j0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at val
          omega
        have noRetry : (u.regValue .rax).toInt ≠ -4 := by
          intro eq
          apply ne4
          apply BitVec.eq_of_toInt_eq
          rw [eq]; decide
        have fields := Receive.write_neg_reply_fields mPhase (Receive.writing_idle mPhase)
          (inv.endpoint.memory.sendPending.writing mPhase) (by subst esNil; rfl)
          (nsm_of_post step post) call cPid nr opened target7 nz
          (reply_result curS pending call selU) neg noRetry
        rw [fields.1] at phase
        cases phase
      · by_cases done : fb + n = chunkSize j0 ∧ j0 + 1 < chunkCount
        · rw [ite_eq_left_of_eq_true _ _ (eq_true done)] at mon
          rw [mon.1] at phase
          simp only [Spec.Gate.Phase.weights.injEq] at phase
          obtain ⟨rfl, rfl, rfl⟩ := phase
          refine ⟨selU, uRIP, ⟨⟨fd, {opened0 with offset := j0 * chunkSize 0 + (fb + n)}, md',
            sz', ps', fdBound, ?_, hfd', target7, writable, ?_, hmd', hfw', hst'⟩⟩⟩
          · exact fd_bytes invU.endpoint.refined.machine selU fdBound
              (fun k lt => (bytes _).trans (fdBytes k lt))
          · show j0 * chunkSize 0 + (fb + n) = (j0 + 1) * chunkSize 0
            rw [done.1, chunkSize_full done.2, Nat.succ_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false done)] at mon
          rw [mon.1, mPhase] at phase
          cases phase
    | run i | schedule t | network n ev | trigger t ev | externalPipeEnd _ | reapExternal t | resume t ans =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, session, _⟩ :=
        Receive.pending_nonreply_preserves_weights (h := h) mi curS found phaseS setupS procReady
          domNone (fun _ eq => by cases eq) step hfd target7 hmd hfw hst
      rw [session, mPhase] at phase
      cases phase
  · -- the final close
    cases d with
    | reply answers =>
      exfalso
      obtain ⟨c, call, cPid, cNr, cArgs⟩ :=
        reply_call (u := u) (es := es) (answers := answers) curS found phaseS
      have gsite : gateSite h s (.reply answers) = .weights := by
        simp [gateSite, actor, curS, site]
      have nr : c.nr = 3 := by rw [cNr, nr3]; decide
      obtain ⟨post, esNil, selU, _, _, _⟩ :=
        Receive.weights_close_reply_post_at inv mi miU step gsite call cPid nr found phaseS
          setupS procReady fromIssue fdBound (cArgs.symm ▸ arg1) hfd target7 lastChunk mPhase mFull
      obtain ⟨caller, pending, _, _⟩ := pendingSyscall?_of curS found phaseS
      have fd32 : (c.args.arg1.setWidth 32).toNat = fd := by
        rw [cArgs, arg1]; simp [BitVec.toNat_ofNat]; omega
      have opened : (Edge.mk s (.reply answers) u es).callFile c =
          some {opened0 with offset := j0 * chunkSize 0 + chunkSize j0} := by
        change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = _
        rw [cPid, fd32]; exact hfd
      exact close_phase mPhase (Receive.writing_idle mPhase)
        (inv.endpoint.memory.sendPending.writing mPhase) (by subst esNil; rfl)
        (nsm_of_post step post) call cPid nr opened target7 lastChunk mFull
        (reply_result curS pending call selU) kw keys j phase
    | run i | schedule t | network n ev | trigger t ev | externalPipeEnd _ | reapExternal t | resume t ans =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, session, _⟩ :=
        Receive.pending_nonreply_preserves_weights (h := h) mi curS found phaseS setupS procReady
          domNone (fun _ eq => by cases eq) step hfd target7 hmd hfw hst
      rw [session, mPhase] at phase
      cases phase

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
