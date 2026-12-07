import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Proof.SessionStepEffect
import ProvableZdr.Gate.Proof.Files.WeightsWriterReady
import ProvableZdr.Gate.Proof.AttestSiteRows

/-! # Reply kernels for WEIGHTS (`write` at 0x40016e and `close` at 0x400232)

Builds on `WrapperReplyKernel` (`wrapper_ret_machine`, `pid1_rseq_none`), `returning_reply_state`,
and `SessionStepEffect` to discharge both emitting syscalls of the WEIGHTS site:

* `weights_write_reply_post`: covers `write(fd, 0x4510c0 + fb, chunkSize j - fb)` at
  `0x40016e -> 0x400170` on both arms of `FileSizeExceeded`, producing both
  `GatePost .weights h s w (.reply answers)` and the exact post-reply machine/monitor
  update needed by the forward `WEIGHTS` loop invariant.
* `weights_close_reply_post`: covers `close(fd)` at `0x400232 -> 0x400234` on the final
  chunk (`j + 1 = chunkCount`, `fileBytes = chunkSize j`), producing both
  `GatePost .weights h s w (.reply answers)` and the post-reply state at `0x400234`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.VM LinuxUser.Syscalls LinuxUser.Syscalls.Files X86 X86Proofs
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def advance_def drain_def emit_def sendFrame_def)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-! ### Monitor field lemmas for `.writing` -/

/-- In `.writing` the monitor has no active request attempt. -/
theorem writing_idle {h kw keys j}
    (phase : (monAt installed h).session.phase = .writing kw keys j) :
    (monAt installed h).active = none := by
  cases act : (monAt installed h).active with
  | none => rfl
  | some idx =>
    obtain ⟨q, _, ok⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active idx act
    change Contracts.Attempt.PhaseOk (monAt installed h).session.phase q at ok
    rw [phase] at ok
    exact ok.elim

/-- A regular-file target `.file 7` is never a VSOCK peer. -/
private theorem file7_peer_none {s : KernelState} {f : OpenFile} (target : f.target = .file 7) :
    installed.vsock.peer s f = none := by
  simp [installed, vsockAPI, target, KernelData.socketForTarget?]

private theorem writing_step_fileResult {s : Session} {kw keys j}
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
  · simp only [advance_def, rejectLoad_def, sendFrame_def, emit_def, Bool.false_eq_true, ↓reduceIte]
    exact drain_short _ short
  · simp only [advance_def, ↓reduceIte]
    split
    · exact drain_short _ short
    · cases hseal : sealReady keys with
      | none =>
        simp only [rejectLoad_def, sendFrame_def, emit_def]
        exact drain_short _ short
      | some f =>
        simp only [sendFrame_def, emit_def]
        exact drain_short _ short

private theorem writing_feed_fileResult {a : Monitor} {kw keys j}
    (phase : a.session.phase = .writing kw keys j) (short : a.session.pending.size < 8) (ok : Bool) :
    Feed a (.fileResult ok) = {a with session := Spec.Gate.step a.session (.fileResult ok)} := by
  rw [feed_def]
  have next := writing_step_fileResult phase short ok
  cases ok
  · simp [Id.run, phase, next]; rfl
  · by_cases hlt : j + 1 < chunkCount
    · simp [Id.run, phase, next, hlt]; rfl
    · cases hseal : sealReady keys <;> simp [Id.run, phase, next, hlt, hseal] <;> rfl

private theorem write_neg_reply_observe {a : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys j} {f : OpenFile}
    (phase : a.session.phase = .writing kw keys j) (idle : a.active = none)
    (out : e.events.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (opened : e.callFile c = some f) (target : f.target = .file 7)
    (nzArg : c.args.arg3 ≠ 0) (result : c.result = some n) (neg : n < 0) (noRetry : n ≠ -4) :
    observe installed a e = Feed a (.fileResult false) := by
  have peerNone : installed.vsock.peer e.before f = none := file7_peer_none target
  have hneq7 : (OpenTarget.file 7 != OpenTarget.file 7) = false := by decide
  have hnz : ¬ (c.args.arg3 = 0#64) := nzArg
  unfold observe
  simp only [Id.run, out, nsm, call, pid, nr, result]
  simp [fileStep_def, phase, opened, target, peerNone, nr, noRetry, hneq7, hnz, neg, idle]
  rfl

/-- Monitor update on a negative non-EINTR write to `.file 7` in `.writing`. -/
theorem write_neg_reply_fields {h : List Edge} {e : Edge} {c : Call} {n : Int} {kw keys j} {f : OpenFile}
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (idle : (monAt installed h).active = none)
    (short : (monAt installed h).session.pending.size < 8)
    (out : e.events.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (opened : e.callFile c = some f) (target : f.target = .file 7)
    (nzArg : c.args.arg3 ≠ 0) (result : c.result = some n) (neg : n < 0) (noRetry : n ≠ -4) :
    let a := monAt installed h
    let b := monAt installed (h ++ [e])
    b.session = {a.session with phase := .sending fail .paused, actions := a.session.actions.push (.send fail)} ∧
    b.valid = a.valid ∧ b.attempts = a.attempts ∧ b.active = a.active ∧
    b.truncateAttempted = a.truncateAttempted ∧ b.pos = a.pos + 1 := by
  intro a b
  have fold : b = {observe installed a e with pos := a.pos + 1} := by
    simp only [b, a, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hobs := write_neg_reply_observe (a := a) phase idle out nsm call pid nr opened target nzArg result neg noRetry
  rw [fold, hobs, writing_feed_fileResult phase short false, writing_step_fileResult phase short false]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem write_pos_reply_observe {a : Monitor} {e : Edge} {c : Call} {n : Nat}
    {kw keys j} {f : OpenFile} {expected : ByteArray} {lastFlag : Bool}
    (phase : a.session.phase = .writing kw keys j) (idle : a.active = none)
    (out : e.events.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (opened : e.callFile c = some f) (target : f.target = .file 7)
    (nzArg : c.args.arg3 ≠ 0) (result : c.result = some (Int.ofNat n)) (pos : 0 < n)
    (actBack : a.session.actions.back? = some (.writeModel j expected lastFlag))
    (stopLe : a.fileBytes + n ≤ expected.size)
    (offEq : f.offset = j * chunkSize 0 + a.fileBytes)
    (memEq : memory e.before pid1 c.args.arg2.toNat n =
      some (expected.extract a.fileBytes (a.fileBytes + n))) :
    observe installed a e =
      if a.fileBytes + n = expected.size ∧ j + 1 < chunkCount then
        Feed {a with fileBytes := 0} (.fileResult true)
      else
        {a with fileBytes := a.fileBytes + n} := by
  have peerNone : installed.vsock.peer e.before f = none := file7_peer_none target
  have hneq7 : (OpenTarget.file 7 != OpenTarget.file 7) = false := by decide
  have hnz : ¬ (c.args.arg3 = 0#64) := nzArg
  have noRetry : (Int.ofNat n : Int) ≠ -4 := by change (n : Int) ≠ -4; omega
  have notNeg : ¬ ((n : Int) < 0) := by omega
  have notZero : n ≠ 0 := Nat.ne_of_gt pos
  have toNatEq : (Int.ofNat n).toNat = n := rfl
  unfold observe
  simp only [Id.run, out, nsm, call, pid, nr, result]
  simp [fileStep_def, phase, opened, target, peerNone, nr, hneq7, hnz, noRetry, notNeg, notZero,
    actBack, toNatEq, stopLe, offEq, memEq, idle]
  split <;> rfl

/-- Monitor update on a positive write to `.file 7` in `.writing`. -/
theorem write_pos_reply_fields {h : List Edge} {e : Edge} {c : Call} {n : Nat}
    {kw keys j} {f : OpenFile} {expected : ByteArray} {lastFlag : Bool}
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (idle : (monAt installed h).active = none)
    (short : (monAt installed h).session.pending.size < 8)
    (out : e.events.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (opened : e.callFile c = some f) (target : f.target = .file 7)
    (nzArg : c.args.arg3 ≠ 0) (result : c.result = some (Int.ofNat n)) (pos : 0 < n)
    (actBack : (monAt installed h).session.actions.back? = some (.writeModel j expected lastFlag))
    (stopLe : (monAt installed h).fileBytes + n ≤ expected.size)
    (offEq : f.offset = j * chunkSize 0 + (monAt installed h).fileBytes)
    (memEq : memory e.before pid1 c.args.arg2.toNat n =
      some (expected.extract (monAt installed h).fileBytes ((monAt installed h).fileBytes + n))) :
    let a := monAt installed h
    let b := monAt installed (h ++ [e])
    let stop := a.fileBytes + n
    (if stop = expected.size ∧ j + 1 < chunkCount then
        b.session = {a.session with phase := .weights kw keys (j + 1)} ∧ b.fileBytes = 0
     else
        b.session = a.session ∧ b.fileBytes = stop) ∧
    b.valid = a.valid ∧ b.attempts = a.attempts ∧ b.active = a.active ∧
    b.truncateAttempted = a.truncateAttempted ∧ b.pos = a.pos + 1 := by
  intro a b stop
  have fold : b = {observe installed a e with pos := a.pos + 1} := by
    simp only [b, a, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hobs := write_pos_reply_observe (a := a) phase idle out nsm call pid nr opened target nzArg
    result pos actBack stopLe offEq memEq
  by_cases hdone : stop = expected.size ∧ j + 1 < chunkCount
  · have hobs1 : observe installed a e = Feed {a with fileBytes := 0} (.fileResult true) := by
      rw [hobs, ite_eq_left hdone]
    rw [fold, hobs1, writing_feed_fileResult (a := {a with fileBytes := 0}) phase short true,
      writing_step_fileResult phase short true]
    simp [a, hdone]
  · have hobs2 : observe installed a e = {a with fileBytes := stop} := by
      rw [hobs, ite_eq_right hdone]
    rw [fold, hobs2]
    simp [a, hdone]

private theorem close_reply_observe {a : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys j} {f : OpenFile}
    (phase : a.session.phase = .writing kw keys j) (idle : a.active = none)
    (out : e.events.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe e = ([], []))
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

/-- Monitor update on the final `close(fd)` of `.file 7` in `.writing`. -/
theorem close_reply_fields {h : List Edge} {e : Edge} {c : Call} {n : Int} {kw keys j} {f : OpenFile}
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (idle : (monAt installed h).active = none)
    (short : (monAt installed h).session.pending.size < 8)
    (out : e.events.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe e = ([], []))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 3)
    (opened : e.callFile c = some f) (target : f.target = .file 7)
    (lastChunk : j + 1 = chunkCount) (fullBytes : (monAt installed h).fileBytes = chunkSize j)
    (result : c.result = some n) :
    let a := monAt installed h
    let b := monAt installed (h ++ [e])
    b.session.pending.size < 8 ∧
    b.valid = a.valid ∧ b.attempts = a.attempts ∧ b.active = a.active ∧
    b.truncateAttempted = a.truncateAttempted ∧ b.fileBytes = 0 ∧ b.pos = a.pos + 1 := by
  intro a b
  have fold : b = {observe installed a e with pos := a.pos + 1} := by
    simp only [b, a, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hobs := close_reply_observe (a := a) phase idle out nsm call pid nr opened target lastChunk fullBytes result
  rw [fold, hobs, writing_feed_fileResult (a := {a with fileBytes := 0}) phase short (n == 0),
    writing_step_fileResult phase short (n == 0)]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hok : (n == 0)
  · simpa using short
  · have notLt : ¬ (j + 1 < chunkCount) := by omega
    simp only [ite_eq_right notLt]
    cases sealReady keys <;> exact short

/-! ### Default-actions `sendFileSizeSignal` drop & refusal dispatch -/

private theorem pid1_sigxfsz_dropped_of_defaultActions
    {k : KernelData} (process : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (defaults : Files.defaultActions k) (active : k.current = some pid1)
    (ctx : Context) (source : ctx.kernel = k) :
    SendSignal.sendFileSizeSignal ctx = .ok ((), ctx) := by
  obtain ⟨t, found, group, _, _⟩ := process.task
  obtain ⟨p, existsGroup, _, _, _⟩ := process.group
  have task : ctx.kernel.currentTask? = some t := by simp [source, KernelData.currentTask?, active, found]
  have proc : ctx.kernel.currentProcess? = some p := by
    rw [KernelData.currentProcess?, task]; change ctx.kernel.process? t.process = some p; rwa [group, source]
  have init : ctx.kernel.unkillable .namespaceInit = true := source ▸ process.unkillable
  have mask : t.blockedSignals = 0 := (quiet.task t found).2.2
  have act : (p.action Signal.SIGXFSZ).handler = Signal.SIG_DFL ∨
      (p.action Signal.SIGXFSZ).handler = Signal.SIG_IGN := defaults .namespaceInit p existsGroup Signal.SIGXFSZ
  have ordinary : (Signal.defaultAction Signal.SIGXFSZ == .stop || Signal.SIGXFSZ == Signal.SIGCONT) = false := by decide
  have stop : (Signal.SIGXFSZ != Signal.SIGSTOP) = true := by decide
  have block : Signal.member t.blockedSignals Signal.SIGXFSZ = false := by rw [mask]; decide
  have unblockable : Signal.unblockable Signal.SIGXFSZ = false := by decide
  have notKill : Signal.SIGXFSZ ≠ Signal.SIGKILL := by decide
  have prep : SendSignal.prepare pid1 t Signal.SIGXFSZ Signal.SI_USER ctx = .ok (.dropped 0, ctx) := by
    cases exiting : t.exitWork.isSome <;> rcases act with hact | hact <;>
      simp [SendSignal.prepare, getCurrentTask, getProcess, task, proc, exiting,
        SendSignal.discardInitStop, stop, SendSignal.action, ordinary, unblockable, notKill, group, block,
        SendSignal.ignored, Signal.Action.ignores, init, hact, Signal.SIG_DFL, Signal.SIG_IGN, get, getThe,
        MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  simp [SendSignal.sendFileSizeSignal, getCurrent, getCurrentTask, source ▸ active, task, prep,
    get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure]

private def KeepsKE {α : Type} (m : SysM α) : Prop :=
  ∀ {ctx v mid}, m.run ctx = .ok (v, mid) → mid.kernel = ctx.kernel ∧ mid.events = ctx.events

private def NoGrowM {α : Type} (m : SysM α) : Prop :=
  ∀ {ctx sid start count rem}, m.run ctx ≠ .error (.input (.grewStack sid start count rem))

private theorem KeepsKE.pure {α} (x : α) : KeepsKE (Pure.pure x) := by
  intro _ _ _ h; cases h; exact ⟨rfl, rfl⟩
private theorem KeepsKE.get : KeepsKE (MonadStateOf.get : SysM Context) := by
  intro _ _ _ h; cases h; exact ⟨rfl, rfl⟩
private theorem KeepsKE.throw {α} (stop : Stop) : KeepsKE (throw stop : SysM α) := by
  intro _ _ _ h; cases h
private theorem KeepsKE.answer : KeepsKE readAnswer := by
  rintro ⟨k, ans, evs, fg, cpu⟩ v mid h; cases ans <;> cases h; exact ⟨rfl, rfl⟩
private theorem KeepsKE.bind {α β} {m : SysM α} {f : α → SysM β}
    (hm : KeepsKE m) (hf : ∀ v, KeepsKE (f v)) : KeepsKE (m >>= f) := by
  intro ctx v mid h
  obtain ⟨a, mid1, h1, h2⟩ := Files.sysm_bind_ok h
  have ⟨k1, e1⟩ := hm h1; have ⟨k2, e2⟩ := hf a h2
  exact ⟨k2.trans k1, e2.trans e1⟩
private theorem KeepsKE.branch {α} {c : Prop} [Decidable c] {l r : SysM α}
    (hl : KeepsKE l) (hr : KeepsKE r) : KeepsKE (if c then l else r) := by
  split <;> assumption

private theorem NoGrowM.pure {α} (x : α) : NoGrowM (Pure.pure x) := by
  intro _ _ _ _ _ h; cases h
private theorem NoGrowM.get : NoGrowM (MonadStateOf.get : SysM Context) := by
  intro _ _ _ _ _ h; cases h
private theorem NoGrowM.invalid {α} : NoGrowM (throw (.input .invalid) : SysM α) := by
  intro _ _ _ _ _ h; cases h
private theorem NoGrowM.answer : NoGrowM readAnswer := by
  rintro ⟨k, ans, evs, fg, cpu⟩ _ _ _ _ h; cases ans <;> cases h
private theorem NoGrowM.bind {α β} {m : SysM α} {f : α → SysM β}
    (hm : NoGrowM m) (hf : ∀ v, NoGrowM (f v)) : NoGrowM (m >>= f) := by
  intro ctx sid start count rem h
  rw [StateT.run_bind] at h
  cases h1 : m.run ctx with
  | error e => rw [h1] at h; cases h; exact hm h1
  | ok p => rw [h1] at h; exact hf p.1 h
private theorem NoGrowM.branch {α} {c : Prop} [Decidable c] {l r : SysM α}
    (hl : NoGrowM l) (hr : NoGrowM r) : NoGrowM (if c then l else r) := by
  split <;> assumption

local macro "ke_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | exact KeepsKE.answer
  | exact KeepsKE.get
  | apply KeepsKE.pure
  | apply KeepsKE.throw
  | apply KeepsKE.branch
  | refine KeepsKE.bind ?_ (fun _ => ?_)
  | (split))

local macro "ng_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | exact NoGrowM.answer
  | exact NoGrowM.get
  | apply NoGrowM.pure
  | apply NoGrowM.invalid
  | apply NoGrowM.branch
  | refine NoGrowM.bind ?_ (fun _ => ?_)
  | (split))

private theorem writeError_read_ke (error : Errno) : KeepsKE (WriteError.read error) := by
  unfold WriteError.read; repeat' ke_step

private theorem writeError_read_ng (error : Errno) : NoGrowM (WriteError.read error) := by
  unfold WriteError.read; repeat' ng_step

private theorem readBeforeSizeCeiling_ke (md : FileMetadata) : KeepsKE (WriteError.readBeforeSizeCeiling md) := by
  unfold WriteError.readBeforeSizeCeiling; repeat' first | apply writeError_read_ke | ke_step

private theorem readBeforeSizeCeiling_ng (md : FileMetadata) : NoGrowM (WriteError.readBeforeSizeCeiling md) := by
  unfold WriteError.readBeforeSizeCeiling; repeat' first | apply writeError_read_ng | ng_step

private theorem failAtFileSizeLimit_eq {k : KernelData} {ctx : Context}
    (process : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (defaults : Files.defaultActions k) (active : k.current = some pid1)
    (source : ctx.kernel = k) :
    failAtFileSizeLimit.run ctx = .ok (Errno.EFBIG.result, ctx) := by
  unfold failAtFileSizeLimit
  rw [StateT.run_bind]
  change (SendSignal.sendFileSizeSignal ctx).bind _ = _
  rw [pid1_sigxfsz_dropped_of_defaultActions process quiet defaults active ctx source]
  rfl

/-- In lean-x86, `WriteError.readAtFileSizeLimit` matches on `peekError?`, which leaves the
context unchanged and gives the error of the first answer. -/
private theorem peekError_run (ctx : Context) :
    (LinuxUser.Syscalls.peekError? : SysM (Option Errno)).run ctx =
      pure ((match ctx.answers with | .error e :: _ => some e | _ => none), ctx) := by
  rcases ctx with ⟨k, answers, evs, fg, cpu⟩
  cases answers with
  | nil => rfl
  | cons a rest => cases a <;> rfl

private theorem readAtFileSizeLimit_facts {k : KernelData} {md : FileMetadata} {answers cpu}
    (process : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (defaults : Files.defaultActions k) (active : k.current = some pid1)
    {v : BitVec 64} {mid : Context}
    (ran : (WriteError.readAtFileSizeLimit md).run ⟨k, answers, [], some [], cpu⟩ = .ok (v, mid)) :
    v.toInt < 0 ∧ v ≠ -4 ∧ mid.kernel = k ∧ mid.events = [] := by
  have hfail := failAtFileSizeLimit_eq (ctx := ⟨k, answers, [], some [], cpu⟩) process quiet defaults active rfl
  unfold WriteError.readAtFileSizeLimit at ran
  simp only [StateT.run_bind, peekError_run, pure_bind] at ran
  cases answers with
  | nil =>
    dsimp only at ran
    rw [hfail] at ran; cases ran; exact ⟨by decide, by decide, rfl, rfl⟩
  | cons x xs =>
    cases x with
    | error err =>
      dsimp only at ran
      split at ran
      · rw [hfail] at ran; cases ran; exact ⟨by decide, by decide, rfl, rfl⟩
      · simp only [StateT.run_bind] at ran
        cases hceil : (WriteError.readBeforeSizeCeiling md).run ⟨k, .error err :: xs, [], some [], cpu⟩ with
        | error _ => rw [hceil] at ran; cases ran
        | ok pair =>
          rw [hceil] at ran
          have ⟨hk, he⟩ := readBeforeSizeCeiling_ke md hceil
          simp only [bind, Except.bind, StateT.run_bind] at ran
          split at ran
          · cases ran
          · cases ran; exact ⟨by cases pair.1 <;> decide, by cases pair.1 <;> decide, hk, he⟩
    | _ =>
      dsimp only at ran
      rw [hfail] at ran; cases ran; exact ⟨by decide, by decide, rfl, rfl⟩

private theorem readAtFileSizeLimit_noGrow {k : KernelData} {md : FileMetadata} {answers cpu}
    (process : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (defaults : Files.defaultActions k) (active : k.current = some pid1)
    {stop : Stop}
    (ran : (WriteError.readAtFileSizeLimit md).run ⟨k, answers, [], some [], cpu⟩ = .error stop) :
    ∀ sid start count rem, stop ≠ .input (.grewStack sid start count rem) := by
  have hfail := failAtFileSizeLimit_eq (ctx := ⟨k, answers, [], some [], cpu⟩) process quiet defaults active rfl
  unfold WriteError.readAtFileSizeLimit at ran
  simp only [StateT.run_bind, peekError_run, pure_bind] at ran
  cases answers with
  | nil => dsimp only at ran; rw [hfail] at ran; cases ran
  | cons x xs =>
    cases x with
    | error err =>
      dsimp only at ran
      split at ran
      · rw [hfail] at ran; cases ran
      · simp only [StateT.run_bind] at ran
        cases hceil : (WriteError.readBeforeSizeCeiling md).run ⟨k, .error err :: xs, [], some [], cpu⟩ with
        | error e' =>
          rw [hceil] at ran; cases ran
          intro sid start count rem h; subst h
          exact readBeforeSizeCeiling_ng md hceil
        | ok pair =>
          rw [hceil] at ran
          simp only [bind, Except.bind, StateT.run_bind] at ran
          split at ran
          · cases ran; intro _ _ _ _ h; cases h
          · cases ran
    | _ => dsimp only at ran; rw [hfail] at ran; cases ran

private theorem body_at_first_attempt_eq {α : Type} (body : SysM α)
    {k answers cpu value last}
    (clear : ∀ sid start count rem,
      body.run ⟨k, answers, [], some [], cpu⟩ ≠ .error (.input (.grewStack sid start count rem)))
    (ran : (growingStacks body).run ⟨k, answers, [], none, cpu⟩ = .ok (value, last)) :
    ∃ next, body.run ⟨k, answers, [], some [], cpu⟩ = .ok (value, next) ∧
      next.kernel = last.kernel ∧ next.events = last.events := by
  unfold growingStacks at ran
  conv at ran => lhs; whnf
  split at ran
  · rename_i sid start count rem grow
    exact (clear sid start count rem grow).elim
  · rename_i v next bodyRan
    cases ran; exact ⟨next, bodyRan, rfl, rfl⟩
  · contradiction

/-- The scalar write handler reaches the size check before it admits any transfer, copies a byte,
applies seals or removes file privileges. Adapted from `Files.WeightsLimitReply`; lean-x86 adds
the `O_DIRECT` gap and the immutable-file refusal before the size check, so the file also needs
`directIo` and `immutableAllowed` (`WriterFileChecks`). -/
private theorem write_at_failed_limit {k table} {args : RawArguments}
    (file : Write.FileTarget.Context k table)
    (known : WriteKnownContext k file.toTransfer) {answers cpu}
    (tableFound : k.currentFileTable? = some table) (selected : k.currentSpace? = some file.space)
    (descriptor : file.descriptor = (args.arg1.setWidth 32).toNat)
    (buffer : file.buffer = args.arg2.toNat) (count : file.request = args.arg3.toNat)
    (range : AddressSpace.isUserRange file.buffer file.request = true)
    (modeled : reachesDevtmpfsFile file.metadata = false)
    (directIo : (file.openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf file.metadata).any (·.buffersDirectIo)) = false)
    (immutableAllowed : file.metadata.immutable = false ∨
      ∃ implementation, implementationOf file.metadata = some implementation ∧
        implementation.refusesImmutable = false)
    (taskAt : ∃ t, k.currentTask? = some t ∧ t.credentials = file.credentials)
    (limitAt : ∃ p, k.currentProcess? = some p ∧ p.limits.get? RLIMIT_FSIZE = some file.limit)
    (failed : FileSizeExceeded file.limit known.effectivePosition file.request) :
    (Write.execute (Write.Arguments.decode args)).run ⟨k,answers,[],some [],cpu⟩ =
      ((WriteError.readAtFileSizeLimit file.metadata).run ⟨k,answers,[],some [],cpu⟩).map
        (fun p => (Outcome.returns p.1,p.2)) := by
  rw [write_dispatch_file file args answers tableFound selected descriptor buffer count range]
  obtain ⟨task,found,creds⟩ := taskAt
  obtain ⟨process,proc,lim⟩ := limitAt
  have limit := resourceLimit_run (growths := some []) (cpu := cpu) k answers [] process file.limit proc lim
  have writable : file.openFile.writable? = some ⟨file.writable⟩ := by simp [OpenFile.writable?,file.writable]
  have kind : file.metadata.kind = .regular := known.regular
  have node : file.metadata.kind.specialDevice?.isSome = false := by rw [kind]; rfl
  have direct := gapOnDirectTransfer_of_regular "write" file.toFileContext kind directIo
  have immutable := immutableRefusal_of_allowed "write" file.metadata immutableAllowed
  unfold Write.executeFile
  simp only [fileContext_selected file.toFileContext,gapOnDeviceNodeOrDevtmpfsFile,node,modeled,
    Bool.false_eq_true,↓reduceIte,pure_bind,writable]
  split
  rotate_left
  · rename_i absent
    have valid : TransferRangeValid file.openFile.offset args.arg3.toNat := count ▸ file.rangeValid
    simp [transferRange?,valid] at absent
    exact False.elim (absent ⟨True.intro⟩)
  rename_i valid available
  simp only [kind,reduceBEq,Bool.false_eq_true,↓reduceIte,direct,immutable,pure_bind,StateT.run_bind,
    limit]
  have current : getCurrentTask.run ⟨k,answers,[],some [],cpu⟩ = .ok (task,⟨k,answers,[],some [],cpu⟩) := by
    simp [getCurrentTask,StateT.run_bind,StateT.run_get,found]
    rfl
  change getCurrentTask.run _ >>= _ = _
  rw [current]
  have eq : ({ file.toFileContext with
      space := file.space, limit := file.limit, credentials := task.credentials
      buffer := args.arg2.toNat, request := args.arg3.toNat, writable := file.writable
      rangeValid := valid.down } : Write.FileTarget.Context k table) = file := by
    cases file
    simp_all
  rw [show ∀ {α β : Type} (a : α) (f : α → Except Stop β), (Except.ok a >>= f) = f a from fun _ _ => rfl]
  have selectedKnown : writeKnownContext? k file.toTransfer = some known := by
    obtain ⟨size,pages,regular,contents⟩ := known
    unfold writeKnownContext?
    split
    · split
      · rename_i n ps lookup
        rw [contents] at lookup
        cases lookup
        rfl
      all_goals rename_i lookup; rw [contents] at lookup; cases lookup
    all_goals rename_i different; rw [regular] at different; cases different
  rw [eq,creds,selectedKnown]
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  have check : (limitRefusal? file.metadata file.toTransfer.openFile file.toTransfer.limit
      known.effectivePosition file.toTransfer.request).run ctx =
      ((WriteError.readAtFileSizeLimit file.metadata).run ctx).map (fun p => (some p.1,p.2)) := by
    unfold limitRefusal?
    split
    · rw [StateT.run_bind]
      cases result : (WriteError.readAtFileSizeLimit file.metadata).run ctx <;> rfl
    · contradiction
  rw [StateT.run_bind]
  unfold WriteKnownContext.refusal? writeRefusal?
  rw [StateT.run_bind]
  change ((_ >>= _) >>= _) = ((WriteError.readAtFileSizeLimit file.metadata).run ctx).map _
  rw [check]
  cases result : (WriteError.readAtFileSizeLimit file.metadata).run ctx <;> rfl

/-- Helper: `write_at_failed_limit` also preserves `r.events = []` on refusal. -/
private theorem refusal_dispatch_full {k : KernelData} {raw : RawArguments} {answers cpu r value mid}
    (noKvm : VM.NoKvm k)
    (body : (Write.execute (Write.Arguments.decode raw)).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.returns value, mid)) (unchanged : mid.kernel = k) (noEv : mid.events = [])
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) :
    r.outcome = .returns value ∧ r.kernel = k ∧ r.events = [] := by
  have which : catalog.lookup 1 = some (fun a => growingStacks (Write.execute (Write.Arguments.decode a))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair actual
  obtain ⟨out, last⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at actual
  obtain ⟨inter, mid1, handler, rest⟩ := Files.sysm_bind_ok actual
  obtain ⟨next, first, eqK, eqE⟩ := body_at_first_attempt_eq _ (fun _ _ _ _ => by rw [body]; intro h; cases h) handler
  rw [body] at first
  cases first
  have hmk : mid1.kernel = k := eqK.symm.trans unchanged
  have hme : mid1.events = [] := eqE.symm.trans noEv
  obtain ⟨task, pre, taskRan, releaseThen⟩ := Files.sysm_bind_ok rest
  unfold getCurrentTask at taskRan
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at taskRan
  split at taskRan <;> try contradiction
  cases taskRan
  obtain ⟨⟨⟩, post, sweep, finished⟩ := Files.sysm_bind_ok releaseThen
  have hnd : (Driver.releaseUnheld task.space).run mid1 = .ok ((), mid1) :=
    VM.releaseUnheld_run_of_allKvmReferenced _ mid1 (hmk ▸ noKvm).allKvmReferenced
  rw [hnd] at sweep
  cases sweep
  cases finished
  exact ⟨rfl, hmk, hme⟩

/-! ### Shared helpers for `SessionStepEffect` on `.weights` syscalls -/

private theorem completed_ready_at_local {s r : KernelState} (src : ReadyToStepAt 0 true s)
    (cpu : VM.ProcessorReady r) (value : BitVec 64) (k : KernelData) :
    ReadyToStepAt 0 true (VM.returned r (Syscall.entryOf s) value k) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  let ctx := (Syscall.entryOf s).complete value
  have flags : ctx.RFLAGS = BitVec.and s.RFLAGS (~~~(0x10000 : BitVec 64)) := by
    change (Syscall.entryOf s).returnPoint.rflags &&& _ = _
    rw [Syscall.entryOf_returnPoint]; rfl
  have valid : Machine.Profile.validSegments ctx = true := by
    have seg : Machine.Profile.validSegments (Machine.ThreadContext.capture s) = true := src.model.valid
    simp only [Machine.Profile.validSegments, Bool.and_eq_true, and_assoc] at seg ⊢
    obtain ⟨_, _, data, bases, _⟩ := seg
    rw [show ctx.CS = Machine.userCodeSegment from rfl, show ctx.SS = Machine.userStackSegment from rfl]
    exact ⟨by decide, by decide, data, bases, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  have tf : Prelude.RFLAGS.TrapFlagClear ctx.RFLAGS := by
    constructor; rw [flags, Syscall.tf_and_not_rf]; exact src.ready.tf.tf
  have rf : Prelude.RFLAGS.ResumeFlagClear ctx.RFLAGS := by
    constructor; rw [flags]; exact Syscall.rf_clear _
  have ac : ctx.RFLAGS.AC = 0 := by
    rw [flags, Syscall.ac_and_not_rf]; exact src.model.ac
  exact ⟨⟨flatCode64_of_validSegments _ valid, cpu.efer, cpu.cr4, cpu.debug, cpu.aet⟩,
    ⟨cpu.event, cpu.active, src.ready.sti, src.ready.movss, src.ready.singleStep, src.ready.taskSwitch,
      src.ready.breakpoint, src.ready.busLock, tf, rf, rfl, cpu.msr⟩,
    @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData r _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ cpu.features,
    ⟨valid, cpu.efer.lma, cpu.efer.lme, ac, cpu.cr0Value, cpu.cr4Value, rfl, cpu.debug.value, cpu.supported⟩⟩

private theorem returned_regValue_rax (s : KernelState) (entry : SyscallEntry) (v : BitVec 64)
    (ext : KernelData) :
    (VM.returned s entry v ext).regValue .rax = v := by
  change (entry.context.set .rax v).get .rax = v
  simp [Machine.ThreadContext.set, Machine.ThreadContext.get]

private theorem returned_regValue_other (s : KernelState) (entry : SyscallEntry) (v : BitVec 64)
    (ext : KernelData) {reg : X86.Syntax.Reg} (hne : reg ≠ .rax) :
    (VM.returned s entry v ext).regValue reg = entry.context.get reg := by
  change (entry.context.set .rax v).get reg = entry.context.get reg
  cases reg <;> first | exact (hne rfl).elim |
    (simp only [Machine.ThreadContext.set, Machine.ThreadContext.get, Syntax.Reg.fin];
     exact Vector.getElem_set_ne _ _ (by decide))

private theorem call_result_of_reply_rax {s u : KernelState} {answers es c} {task : Task} {v : BitVec 64}
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (curS : s.external.current = some pid1)
    {caller : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some caller)
    (uTask : u.external.task? pid1 = some {task with phase := .user})
    (uRax : u.regValue .rax = v) :
    c.result = some v.toInt := by
  unfold Edge.call at call
  simp only [curS, pending, uTask, bind, Option.bind, pure] at call
  cases Option.some.inj call
  exact congrArg (fun x : BitVec 64 => some x.toInt) uRax

private theorem weights_reply_proc
    {h s w u es answers} {task : Task} {entry : SyscallEntry}
    {caller : KernelData.PendingSyscall s.external pid1} {r : Syscalls.Result} {value issuePC retPC : BitVec 64}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
      ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = issuePC ∧
      entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
    (retDef : retPC = issuePC + 2#64)
    (pending : s.external.pendingSyscall? pid1 = some caller)
    (ran : Syscalls.execute s.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (retOut : r.outcome = .returns value) (rTasks : r.kernel.tasks = s.external.tasks)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ cPend : KernelData.PendingSyscall r.kernel pid1,
      u = Engine.resumeSyscall {s with external := r.kernel} cPend (Engine.returnFromSyscall cPend.entry value) ∧
      es = r.events ∧ Control.selected u ∧ u.RIP = retPC ∧
      VM.SyscallSetup u ∧ ReadyToStepAt 0 true u ∧
      cPend.task = task ∧ cPend.entry = entry ∧
      u.regValue .rax = value ∧
      (∀ reg : X86.Syntax.Reg, reg ≠ .rax → u.regValue reg = entry.context.get reg) := by
  obtain ⟨issueBefore, jIn, startReady, atIssue, entEq⟩ := fromIssue
  have oldFound : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have callerTask : caller.task = task := Option.some.inj (oldFound.symm.trans found)
  have callerEntry : caller.entry = entry :=
    Task.Phase.syscall.inj ((Cleanup.phase_of_pending caller).symm.trans (callerTask ▸ phaseS))
  have quiet : ∀ a, r.kernel.task? pid1 = some a → a.signalPending = false ∧ a.rseqNotify = false := by
    intro a look
    have was : s.external.task? pid1 = some a := by simpa only [KernelData.task?, rTasks] using look
    exact ⟨inv.endpoint.pid1Quiet.not_pending was, (pid1_rseq_none mi was).2⟩
  obtain ⟨cPend, returned, evEq⟩ :=
    returning_reply_state pending (inv.endpoint.pid1Process.seccomp caller) ran retOut quiet step
  have cTask : cPend.task = task := by
    have cp : r.kernel.task? pid1 = some cPend.task := Option.get_mem cPend.present
    have p1 : s.external.task? pid1 = some cPend.task := by simpa only [KernelData.task?, rTasks] using cp
    exact Option.some.inj (p1.symm.trans found)
  have cEntry : cPend.entry = entry :=
    Task.Phase.syscall.inj ((Cleanup.phase_of_pending cPend).symm.trans (cTask ▸ phaseS))
  have atRet : u = VM.returned s entry value u.external := by
    rw [returned]; change VM.returned s cPend.entry value _ = _; rw [cEntry]; rfl
  have atPC : entry.returnPoint.rip = retPC := by
    rw [entEq, Syscall.entryOf_returnPoint]
    change issueBefore.RIP + 2 = retPC
    rw [atIssue, retDef]; rfl
  have uRIP : u.RIP = retPC := by
    rw [atRet]; change (entry.complete value).RIP = retPC; simpa [SyscallEntry.complete] using atPC
  have uSel : Control.selected u := by
    rw [returned]
    refine ⟨?_, ?_⟩
    · change r.kernel.current = some pid1; exact cPend.selected
    · have present : (Engine.resumeSyscall {s with external := r.kernel} cPend
          (Engine.returnFromSyscall cPend.entry value)).external.task? pid1 =
          some {cPend.task with phase := .user} := by simp [Engine.resumeSyscall, task?_setTask]
      simp [present, Task.Phase.isUser]
  have setupU : VM.SyscallSetup u :=
    atRet ▸ (show VM.SyscallSetup (VM.returned s entry value u.external) from ⟨setupS.lstar, setupS.sce⟩)
  have readyU : ReadyToStepAt 0 true u := by
    rw [atRet, entEq]
    exact completed_ready_at_local (startReady.attemptState jIn.bits) procReady value u.external
  have uRax : u.regValue .rax = value := by
    rw [atRet]; exact returned_regValue_rax s entry value u.external
  have uOther : ∀ reg : X86.Syntax.Reg, reg ≠ .rax → u.regValue reg = entry.context.get reg := by
    intro reg hne
    rw [atRet]; exact returned_regValue_other s entry value u.external hne
  exact ⟨cPend, returned, evEq, uSel, uRIP, setupU, readyU, cTask, cEntry, uRax, uOther⟩

private theorem weights_reply_inputs {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1 ∨ c.nr = 3)
    (actor : e.actor = some pid1)
    (exits : ∀ ev ∈ e.events, ∀ pid st, ev ≠ .exit pid st)
    (nsm : installed.nsm.observe e = ([], [])) :
    rxAt installed (h ++ [e]) = rxAt installed h := by
  rcases nr with h1 | h3
  · simp [rxAt, received, List.filterMap_append, List.flatMap_append, call, pid, h1, actor, nsm,
      bind, Option.bind, guard, failure, Alternative.failure]
    intro ev mem; cases ev with | exit p st => exact (exits _ mem p st rfl).elim | _ => rfl
  · simp [rxAt, received, List.filterMap_append, List.flatMap_append, call, pid, h3, actor, nsm,
      bind, Option.bind, guard, failure, Alternative.failure]
    intro ev mem; cases ev with | exit p st => exact (exits _ mem p st rfl).elim | _ => rfl

private theorem weights_reply_sockets {h : List Edge} {e : Edge} {c : Call} {f : OpenFile}
    (call : e.call = some c) (nr : c.nr = 1 ∨ c.nr = 3)
    (opened : e.callFile c = some f) (target : f.target = .file 7)
    (out : e.events.filterMap installed.vsock.output = []) :
    socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
  unfold socketHistory
  rw [List.foldl_append]
  change (List.foldl _ (socketHistory installed (history h)) [e]) = _
  have sid : (e.callFile c).bind installed.vsock.socketId = none := by
    rw [opened]; simp [installed, vsockAPI, target]
  rcases nr with h1 | h3
  · simp only [List.foldl_cons, List.foldl_nil, call, h1, out, sid]; rfl
  · simp only [List.foldl_cons, List.foldl_nil, call, h3, out, sid]; rfl

private theorem weights_ret_cuts {h s w u es answers} {retPC : BitVec 64}
    (retWhich : retPC = 0x400170 ∨ retPC = 0x400234)
    (uSel : Control.selected u) (uRIP : u.RIP = retPC)
    {task : Task} (uTask : u.external.task? pid1 = some {task with phase := .user})
    (uGateByte : ∀ a, Control.gateByte u a = Control.gateByte s a)
    (pendShort : (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.pending.size < 8) :
    CutArrival h s (.reply answers) u es w := by
  have uNonUser : ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP = retPC := by
    intro ctx hctx
    have cap := Control.activeContext uSel.1 uSel.2
    cases Option.some.inj (cap.symm.trans hctx)
    exact uRIP
  intro oldCuts
  refine ⟨?_, ?_, ?_, ?_, ?_,
    CreateOpenCut.away (by rw [uRIP]; rcases retWhich with rfl | rfl <;> decide),
    fun _ => pendShort,
    fun a lo hi => by rw [uGateByte a]; exact oldCuts.lowPagesClear a lo hi⟩
  · rintro ⟨_, _, pcRec⟩; rw [uRIP] at pcRec
    rcases retWhich with rfl | rfl <;> exact absurd pcRec (by decide)
  · intro _ mem; rw [uRIP] at mem
    rcases retWhich with rfl | rfl <;> exact absurd mem (by decide)
  · intro _ mem; rw [uRIP] at mem
    rcases retWhich with rfl | rfl <;> exact absurd mem (by decide)
  · intro _ atP; rw [uRIP] at atP
    rcases retWhich with rfl | rfl <;> exact absurd atP (by decide)
  · rintro (⟨ctx, hctx, mem⟩ | ⟨t', ent', tFound, hPend, _⟩)
    · have rip := uNonUser ctx hctx; rw [rip] at mem
      rcases retWhich with rfl | rfl <;> exact absurd mem (by decide)
    · cases Option.some.inj (uTask.symm.trans tFound); simp [Task.Phase.syscallEntry?] at hPend

private theorem weights_ret_refinement {h s w u es answers c} {retPC : BitVec 64}
    (inv : Invariant installed h s w) (mi' : MachineInv u)
    (retWhich : retPC = 0x400170 ∨ retPC = 0x400234)
    (site : gateSite h s (.reply answers) = .weights)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 1 ∨ c.nr = 3)
    (esNil : es = [])
    (curS : s.external.current = some pid1)
    {task : Task} (found : s.external.task? pid1 = some task)
    {rKernel : KernelData}
    (uExt : u.external = rKernel.setTask pid1 {task with phase := .user})
    (rTasks : rKernel.tasks = s.external.tasks)
    (rProcs : rKernel.processes = s.external.processes)
    (rSpaces : rKernel.spaces = s.external.spaces)
    (uSel : Control.selected u) (uRIP : u.RIP = retPC)
    (uSetup : VM.SyscallSetup u) (uReady : ReadyToStepAt 0 true u)
    (imagesU : Control.ImageLayout (h ++ [⟨s, .reply answers, u, es⟩]) u)
    (backGrows : s.external.backing.nextPage ≤ u.external.backing.nextPage)
    (uGateByte : ∀ a, Control.gateByte u a = Control.gateByte s a)
    (privU : Control.PrivateWrites u.external)
    (attemptsEq : (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).attempts =
      (monAt installed h).attempts) :
    Refinement installed (h ++ [⟨s, .reply answers, u, es⟩]) u w := by
  let e : Edge := ⟨s, .reply answers, u, es⟩
  have uSpaces : u.external.spaces = s.external.spaces := by rw [uExt]; exact rSpaces
  have uProcs : u.external.processes = s.external.processes := by rw [uExt]; exact rProcs
  have siteS : siteAt h s = .weights := by
    have act : actor s (.reply answers) = some pid1 := (Files.actor_of_call call).trans (congrArg some pid)
    simpa [gateSite, act] using site
  have enterU : enterSite u = none := by
    rcases retWhich with rfl | rfl <;> simp [enterSite, uSel.1, uSel.2, uRIP, ReleasePC.failHeaders]
  have siteU : siteAt (h ++ [e]) u = .weights := by
    have fold : (h ++ [e]).foldl (fun st x => (enterSite x.before).getD st) .boot = siteAt h s := by
      simp [List.foldl_append, siteAt, e]
    simp only [siteAt, enterU, fold, Option.getD_none]; exact siteS
  have wireRef : WireRefinement installed (h ++ [e]) u w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro header _ mem; rw [uRIP] at mem
      cases header <;> rcases retWhich with rfl | rfl <;> exact absurd mem (by decide)
    · intro _ _ _ _ _ atRF; rw [siteU] at atRF; cases atRF
    · intro _ mem; rw [uRIP] at mem
      rcases retWhich with rfl | rfl <;> exact absurd mem (by decide)
    · intro _ _ _ _ _ wr; rw [siteU] at wr; simp [Site.writes] at wr
    · intro _ atRF; rw [siteU] at atRF; cases atRF
    · intro _ wr; rw [siteU] at wr; simp [Site.writes] at wr
    · intro _ atRF; rw [siteU] at atRF; cases atRF
    · intro _ wr; rw [siteU] at wr; simp [Site.writes] at wr
    · intro _ lo _; rw [uRIP] at lo
      rcases retWhich with rfl | rfl <;> exact absurd lo (by decide)
    · intro _ mem; rw [siteU] at mem
      exact absurd mem (by decide : Site.weights ∉ [.attest, .document, .readFrame, .fail])
  have oldRef := inv.endpoint.refined
  have attemptsRef : AttemptRefinement installed (history (h ++ [e])) := by
    apply Successor.attempts_quiet_syscall (e := e) oldRef.attempts rfl attemptsEq
    · intro c' hc' _; obtain rfl := Option.some.inj (call.symm.trans hc'); rcases nr with h1 | h3 <;> omega
    · intro c' hc' _; obtain rfl := Option.some.inj (call.symm.trans hc'); rcases nr with h1 | h3 <;> omega
    · exact Successor.sinkRead_none_of_nr (fun c' hc' _ => by
        obtain rfl := Option.some.inj (call.symm.trans hc'); rcases nr with h1 | h3 <;> omega)
    · intro tid gt
      have ne : pid1 ≠ tid := by intro eq; rw [← eq] at gt; exact Nat.lt_irrefl 1 gt
      simp [executed, e, curS, ne]
    · intro tid gt
      have ne : pid1 ≠ tid := by intro eq; rw [← eq] at gt; exact Nat.lt_irrefl 1 gt
      simp [childSelected, e, curS, ne]
    · exact esNil
    · intro tid gt
      have ne : pid1 ≠ tid := by intro eq; rw [← eq] at gt; exact Nat.lt_irrefl 1 gt
      change u.external.task? tid = s.external.task? tid
      rw [uExt, task?_setTask, if_neg ne]
      simp only [KernelData.task?, rTasks]
    · intro tid _
      change u.external.process? tid.toProcessId = s.external.process? tid.toProcessId
      simp only [KernelData.process?, uProcs]
  have machRef : Control.MachineControl (h ++ [e]) u :=
    wrapper_ret_machine inv mi' uSel
      (match retWhich with | .inl h => .inr (.inl (uRIP.trans h)) | .inr h => .inr (.inr (uRIP.trans h)))
      uSetup uReady imagesU uSpaces backGrows uGateByte privU
  have killRef : KillCut installed (h ++ [e]) u :=
    Successor.kill_away uSel
      (by rw [uRIP]; rcases retWhich with rfl | rfl <;> decide)
      (by rw [uRIP]; rcases retWhich with rfl | rfl <;> decide)
  have lifeRef : ChildLifetime (h ++ [e]) u := by
    apply oldRef.lifetime.advance (e := e)
    · simp only [childAfter, e, call, pid]
      rcases nr with h1 | h3
      · simp [h1]
      · simp [h3]
    · intro tid mem
      change tid ∈ u.external.tasks at mem
      rw [uExt, KernelData.setTask, Std.TreeMap.mem_insert] at mem
      rcases mem with same | kept
      · cases Std.LawfulEqCmp.eq_of_compare same
        apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
        change (s.external.task? pid1).isSome = true
        rw [found]; rfl
      · simpa only [rTasks] using kept
    · intro p mem
      change p ∈ u.external.processes at mem
      simpa only [uProcs] using mem
    · intro _ _ _ _
      rw [uRIP]
      rcases retWhich with rfl | rfl <;> exact .inl ⟨by decide, by decide⟩
  exact ⟨fun _ => wireRef, attemptsRef, machRef, killRef, lifeRef⟩

private theorem writing_no_overflow {h s w kw keys j}
    (inv : Invariant installed h s w)
    (phase : (monAt installed h).session.phase = .writing kw keys j) :
    ¬ OverflowSeen h := fun seen => by
  have terminal := (inv.endpoint.overflow seen).1
  rw [phase] at terminal
  exact terminal

private theorem writing_no_overflow_snoc {h s w u es answers c kw keys j}
    (inv : Invariant installed h s w)
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (nr : c.nr = 1 ∨ c.nr = 3) :
    ¬ OverflowSeen (h ++ [⟨s, .reply answers, u, es⟩]) := by
  rintro ⟨z, mem, late⟩
  rcases List.mem_append.mp mem with past | last
  · exact writing_no_overflow inv phase ⟨z, past, late⟩
  · obtain rfl := List.mem_singleton.mp last
    obtain ⟨other, _, atCall, _, num, _⟩ := late
    obtain rfl := Option.some.inj (call.symm.trans atCall)
    rcases nr with h1 | h3 <;> omega

private theorem exec_stdio_of_nr {s u es answers c}
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 1 ∨ c.nr = 3) :
    ExecStdio ⟨s, .reply answers, u, es⟩ := by
  intro tid hexec
  exfalso
  have curS : s.external.current = some pid1 := (Files.actor_of_call call).trans (congrArg some pid)
  unfold executed at hexec
  dsimp only [Id.run] at hexec
  by_cases htid : tid = pid1
  · subst htid
    cases hp : s.external.pendingSyscall? pid1 with
    | none => simp [Edge.call, curS, hp] at call
    | some pend =>
      have htk : s.external.task? pid1 = some pend.task := Option.get_mem pend.present
      have hph : pend.task.phase = .syscall pend.entry := Cleanup.phase_of_pending pend
      have hnr : (Engine.syscallNumber pend.entry.context).toNat = c.nr := by
        simp [Edge.call, curS, hp] at call; subst c; rfl
      have ne59 : Engine.syscallNumber pend.entry.context ≠ 59#64 := by
        intro eq59
        have : c.nr = 59 := by rw [← hnr, eq59]; rfl
        rcases nr with h1 | h3 <;> omega
      simp [curS, htk, hph, hp, ne59] at hexec
  · have ne : (s.external.current != some tid) = true := by
      rw [curS]; simp [bne_iff_ne, Ne.symm htid]
    simp [ne] at hexec

private theorem tty_empty_of_eq {s u : KernelState} (h : u.external.ttys = s.external.ttys) :
    ∀ t, ttyWritten s u t = [] := by
  intro t
  unfold ttyWritten
  simp only [KernelData.tty?, h]
  cases s.external.ttys.get? t <;> simp

private theorem onlyModelFile_unchanged {h s w u es answers c}
    (inv : Invariant installed h s w)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (fsEq : u.external.fileSystem = s.external.fileSystem)
    (backEq : u.external.backing = s.external.backing) :
    OnlyModelFile ⟨s, .reply answers, u, es⟩ :=
  onlyModelFile_of_frame (Files.shape_before_pid1_call inv call pid)
    ⟨fsEq, fun _ _ _ _ => by rw [backEq]⟩

private theorem readPrefix_drop (space : AddressSpace) (backing : BackingStore) (access : AddressSpace.Access) :
    ∀ fb m addr, (space.readPrefix backing access addr (fb + m)).bytes.length = fb + m →
      (space.readPrefix backing access (addr + fb) m).bytes =
        (space.readPrefix backing access addr (fb + m)).bytes.drop fb
  | 0, m, addr, _ => by simp
  | fb + 1, m, addr, hlen => by
    rw [show fb + 1 + m = (fb + m) + 1 by omega] at hlen ⊢
    simp only [AddressSpace.readPrefix] at hlen
    split at hlen
    · simp at hlen
    · rename_i huser
      cases hrb : space.readByte? backing access addr with
      | none => simp [hrb] at hlen
      | some b =>
        simp only [hrb, List.length_cons] at hlen
        have hlen' : (space.readPrefix backing access (addr + 1) (fb + m)).bytes.length = fb + m := by omega
        have ih := readPrefix_drop space backing access fb m (addr + 1) hlen'
        have hstep : (space.readPrefix backing access addr (fb + m + 1)).bytes =
            b :: (space.readPrefix backing access (addr + 1) (fb + m)).bytes := by
          rw [AddressSpace.readPrefix]; simp [huser, hrb]
        rw [show addr + (fb + 1) = (addr + 1) + fb by omega, ih, hstep]
        rfl

private theorem octets_drop_take (bs : List UInt8) (fb n : Nat) :
    octets ((bs.drop fb).take n) = (octets bs).extract fb (fb + n) := by
  apply ByteArray.ext
  apply Array.ext
  · simp [octets]
  · intro i hi1 hi2
    simp only [octets, ByteArray.extract, ByteArray.copySlice] at hi1 hi2 ⊢
    simp [List.getElem_take, List.getElem_drop]

/-- Helper: `memory` on a subrange of `0x4510c0` matches `plain.extract fb (fb + n)`. -/
private theorem bytesAt_extract_sub {s : KernelState} {plain : ByteArray} {fb n : Nat}
    (data : bytesAt s 0x4510c0 plain) (bound : fb + n ≤ plain.size) :
    memory s pid1 (0x4510c0 + fb) n = some (plain.extract fb (fb + n)) := by
  unfold bytesAt at data
  unfold memory at data ⊢
  cases htk : s.external.task? pid1 with
  | none => simp [htk] at data
  | some t =>
    cases hsp : s.external.space? t.space with
    | none => simp [htk, hsp] at data
    | some sp =>
      simp only [htk, hsp, bind, Option.bind, guard, pure, Pure.pure, Alternative.failure, failure] at data ⊢
      by_cases hlenEq : (sp.readPrefix s.external.backing .read 0x4510c0 plain.size).bytes.length = plain.size
      · simp only [hlenEq, beq_self_eq_true, ↓reduceIte] at data
        have hoct : octets (sp.readPrefix s.external.backing .read 0x4510c0 plain.size).bytes = plain :=
          Option.some.inj data
        have hsplit : plain.size = fb + (plain.size - fb) := by omega
        have hdrop := readPrefix_drop sp s.external.backing .read fb (plain.size - fb) 0x4510c0
          (hsplit ▸ hlenEq)
        have htake := VM.readPrefix_take sp s.external.backing .read n (plain.size - fb) (0x4510c0 + fb) (by omega)
        have hsub : (sp.readPrefix s.external.backing .read (0x4510c0 + fb) n).bytes =
            ((sp.readPrefix s.external.backing .read 0x4510c0 plain.size).bytes.drop fb).take n := by
          rw [htake, hdrop, ← hsplit]
        have hsubLen : (sp.readPrefix s.external.backing .read (0x4510c0 + fb) n).bytes.length = n := by
          rw [hsub, List.length_take, List.length_drop, hlenEq]; omega
        simp only [hsubLen, beq_self_eq_true, ↓reduceIte]
        congr 1
        rw [hsub, octets_drop_take, hoct]
      · simp [hlenEq] at data

/-! ### `write` reply kernel (`0x40016e -> 0x400170`) -/

set_option maxHeartbeats 1600000 in
/-- Full reply kernel for WEIGHTS' regular-file `write` at `0x40016e -> 0x400170`.
Discharges `GatePost .weights` via `SessionStepEffect` and returns the post-reply state
for the forward `SoloWeightsInv` induction. -/
theorem weights_write_reply_post_at
    {h s w u es answers c task entry kw keys j fd opened md sz ps} {plain : ByteArray} {fb : Nat}
    (inv : Invariant installed h s w) (mi : MachineInv s) (miU : MachineInv u)
    (step : Engine.step P s (.reply answers) = .next u es)
    (site : gateSite h s (.reply answers) = .weights)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 1)
    (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
      ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x40016e ∧
      entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
    (noChild : ProcessDomain s.external none)
    (jBound : j < chunkCount)
    (plainSize : plain.size = chunkSize j)
    (fbLt : fb < chunkSize j)
    (fdBound : fd ≤ 0x7fffffff)
    (arg1 : c.args.arg1 = BitVec.ofNat 64 fd)
    (arg2 : c.args.arg2 = 0x4510c0 + BitVec.ofNat 64 fb)
    (arg3 : c.args.arg3 = BitVec.ofNat 64 (chunkSize j - fb))
    (fdOpen : descriptorFile? s pid1 fd = some opened)
    (target : opened.target = .file 7)
    (writable : opened.Writable)
    (offEq : opened.offset = j * chunkSize 0 + fb)
    (mdFound : s.external.fileSystem.metadata.get? 7 = some md)
    (fileWriteInv : VM.FileWriteInvariant s.external 7 sz ps)
    (storage : Files.WeightsStorage 222 s.external)
    (plainAt : bytesAt s 0x4510c0 plain)
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (actBack : (monAt installed h).session.actions.back? =
      some (.writeModel j plain (j + 1 == chunkCount)))
    (fbEq : (monAt installed h).fileBytes = fb) :
    GatePost .weights h s w (.reply answers) ∧
    es = [] ∧ Control.selected u ∧ u.RIP = 0x400170 ∧
    (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
    (∀ r : X86.Syntax.Reg, r ≠ .rax → r ≠ .rcx → r ≠ .r11 →
      u.regValue r = entry.context.get r) ∧
    ((u.regValue .rax).toInt < 0 ∧ u.regValue .rax ≠ -4 ∨
     ∃ n md' sz' ps', 0 < n ∧ n ≤ chunkSize j - fb ∧
       u.regValue .rax = BitVec.ofNat 64 n ∧
       u.external.fileSystem.metadata.get? 7 = some md' ∧
       VM.FileWriteInvariant u.external 7 sz' ps' ∧
       Files.WeightsStorage 222 u.external ∧
       descriptorFile? u pid1 fd = some {opened with offset := j * chunkSize 0 + (fb + n)} ∧
       (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
       (if fb + n = chunkSize j ∧ j + 1 < chunkCount then
          (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session =
            {(monAt installed h).session with phase := .weights kw keys (j + 1)} ∧
          (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).fileBytes = 0
        else
          (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session = (monAt installed h).session ∧
          (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).fileBytes = fb + n)) := by
  let e : Edge := ⟨s, .reply answers, u, es⟩
  have mi' : MachineInv u := miU
  have fd32 : (c.args.arg1.setWidth 32).toNat = fd := by
    rw [arg1]; simp [BitVec.toNat_ofNat]; omega
  have callFileEq : e.callFile c = some opened := by
    change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some opened
    rw [pid, fd32]; exact fdOpen
  have curS : s.external.current = some pid1 := (Files.actor_of_call call).trans (congrArg some pid)
  obtain ⟨caller, pending, _, _⟩ := pendingSyscall?_of curS found phaseS
  obtain ⟨r, dispatch, _⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call pid
  have cNr : Engine.syscallNumber caller.entry.context = BitVec.ofNat 64 c.nr := by
    simp [Edge.call, curS, pending] at call; subst c; simp
  have cArgs : Engine.syscallArguments caller.entry.context = c.args := by
    simp [Edge.call, curS, pending] at call; subst c; rfl
  have hdis1 : Syscalls.execute s.external 1 c.args answers (Engine.cpuInfo P) = .ok r := by
    rw [nr] at dispatch; exact dispatch
  have ranCaller : Syscalls.execute s.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    rw [cNr, nr, cArgs]; exact hdis1
  -- Build `WriterFileChecks` from `mi.file7` + `fileWriteInv`.
  have chunkLe : chunkSize j ≤ 1048576 := by unfold chunkSize; split <;> decide
  have remLe : c.args.arg3.toNat ≤ chunkSize j := by
    rw [arg3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have remEq : c.args.arg3.toNat = chunkSize j - fb := by
    rw [arg3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have remPos : 0 < c.args.arg3.toNat := by omega
  have nzArg3 : c.args.arg3 ≠ 0 := fun h0 => by rw [h0] at remPos; exact Nat.lt_irrefl 0 remPos
  have ptrEq : c.args.arg2 = 0x4510c0 + BitVec.ofNat 64 (chunkSize j - c.args.arg3.toNat) := by
    rw [arg2, remEq, Nat.sub_sub_self (Nat.le_of_lt fbLt)]
  have offLe : opened.offset ≤ Files.weightsBytes := by
    change opened.offset ≤ 7160348928
    rw [offEq]
    simpa only [Nat.add_zero] using Receive.weights_write_end_bound jBound rfl (by omega) (Nat.le_refl 0)
  have openedStatus : opened.status = 0x8001 := by
    have hfd := fdOpen
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfd
    obtain ⟨_, _, _, _, ent, _, hofd⟩ := hfd
    exact mi.file7.ofd ent.openFileId opened md hofd target writable mdFound
  have mdShape := mi.file7.metadata md mdFound
  obtain ⟨lim, hlim⟩ := mi.file7.limits
  have idMapped : s.external.hostFacts.fileIdentitiesMapped = .known true := congrArg Prod.fst hlim
  have inheritedLim : ∀ p, s.external.process? .namespaceInit = some p → p.limits.get? RLIMIT_FSIZE = some lim := by
    intro p hp; have h2 := congrArg Prod.snd hlim
    simpa only [Files.writerLimits, hp, Option.bind_some] using h2
  obtain ⟨table, file, known, hfile7, hlimEq, hposEq, checks⟩ :=
    Files.writer_checks_of_file_source inv call pid callFileEq target remLe ptrEq openedStatus offLe
      mdFound mdShape.regular mdShape.tmpfs mdShape.maximum mdShape.seals inheritedLim idMapped fileWriteInv
  have idle := writing_idle phase
  have short := inv.endpoint.memory.sendPending.writing phase
  have noSeen := writing_no_overflow inv phase
  have noSeen' := writing_no_overflow_snoc inv phase call (.inl nr)
  have execStdio := exec_stdio_of_nr call pid (.inl nr)
  have writerPolicy := Receive.weights_write_policy call pid nr ⟨opened, callFileEq, target⟩
  have layout := inv.endpoint.refined.machine.images
  have oldPriv := inv.endpoint.refined.machine.privateWrites
  -- Split on `FileSizeExceeded`!
  by_cases failed : FileSizeExceeded file.limit known.effectivePosition file.request
  · -- ARM 1: `FileSizeExceeded` refusal!
    have hdisp := write_at_failed_limit file known checks.tableFound checks.selected checks.descriptor
      checks.buffer checks.count checks.range checks.modeled checks.directIo checks.immutableAllowed
      checks.task checks.limit failed
      (answers := answers) (cpu := Engine.cpuInfo P)
    have hrun : (Write.execute (Write.Arguments.decode c.args)).run
        ⟨s.external, answers, [], some [], Engine.cpuInfo P⟩ =
        ((WriteError.readAtFileSizeLimit file.metadata).run
          ⟨s.external, answers, [], some [], Engine.cpuInfo P⟩).map (fun p => (Outcome.returns p.1, p.2)) := hdisp
    have hreadOk : ∃ v mid, (WriteError.readAtFileSizeLimit file.metadata).run
        ⟨s.external, answers, [], some [], Engine.cpuInfo P⟩ = .ok (v, mid) := by
      cases hlimR : (WriteError.readAtFileSizeLimit file.metadata).run
          ⟨s.external, answers, [], some [], Engine.cpuInfo P⟩ with
      | ok p => exact ⟨p.1, p.2, rfl⟩
      | error err =>
        exfalso
        rw [hlimR] at hrun
        have which : catalog.lookup 1 = some (fun a => growingStacks (Write.execute (Write.Arguments.decode a))) := rfl
        have hdis1' := hdis1
        unfold Syscalls.execute at hdis1'; rw [which] at hdis1'
        unfold runOutcome at hdis1'; dsimp only [bind, Except.bind] at hdis1'
        split at hdis1' <;> try contradiction
        rename_i pair actual
        unfold withDriverReleaseOnReturn at actual
        obtain ⟨_, _, handler, _⟩ := Files.sysm_bind_ok actual
        have noGrow := readAtFileSizeLimit_noGrow inv.endpoint.pid1Process inv.endpoint.pid1Quiet
          mi.defaultActions curS hlimR
        have := Files.body_at_first_attempt _ (by
          rw [hrun]; intro sid start count rem heq; exact noGrow sid start count rem (Except.error.inj heq)) handler
        obtain ⟨_, hfirst, _⟩ := this
        rw [hrun] at hfirst; cases hfirst
    obtain ⟨v, mid, hread⟩ := hreadOk
    obtain ⟨vNeg, vNoRetry, midK, midEv⟩ :=
      readAtFileSizeLimit_facts inv.endpoint.pid1Process inv.endpoint.pid1Quiet mi.defaultActions curS hread
    have bodyOk : (Write.execute (Write.Arguments.decode c.args)).run
        ⟨s.external, answers, [], some [], Engine.cpuInfo P⟩ = .ok (.returns v, mid) := by
      rw [hrun, hread]; rfl
    obtain ⟨rOut, rK, rEv⟩ := refusal_dispatch_full inv.endpoint.noKvm bodyOk midK midEv hdis1
    obtain ⟨cPend, uResumed, esEq, uSel, uRIP, uSetup, uReady, cTaskEq, _, uRax, uOther⟩ :=
      weights_reply_proc (retPC := 0x400170) inv mi found phaseS setupS procReady fromIssue (by decide)
        pending ranCaller rOut (by rw [rK]) step
    have esNil : es = [] := esEq.trans rEv
    have outNil : es.filterMap installed.vsock.output = [] := by rw [esNil]; rfl
    have noExit : ∀ ev ∈ es, ∀ p st, ev ≠ .exit p st := by rw [esNil]; intro _ h; cases h
    have uExt : u.external = r.kernel.setTask pid1 {task with phase := .user} := by
      rw [uResumed]; simp [Engine.resumeSyscall, cTaskEq]
    have uTask : u.external.task? pid1 = some {task with phase := .user} := by simp [uExt, task?_setTask]
    have uNsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt, rK]; rfl
    have uFs : u.external.fileSystem = s.external.fileSystem := by rw [uExt, rK]; rfl
    have uBack : u.external.backing = s.external.backing := by rw [uExt, rK]; rfl
    have uTtys : u.external.ttys = s.external.ttys := by rw [uExt, rK]; rfl
    have uSpaces : u.external.spaces = s.external.spaces := by rw [uExt, rK]; rfl
    have uGateByte (a : Nat) : Control.gateByte u a = Control.gateByte s a := by
      simp only [Control.gateByte, uTask, found, KernelData.space?, uSpaces, uBack, bind, Option.bind]
    have uOtherReg : ∀ reg : X86.Syntax.Reg, reg ≠ .rax → reg ≠ .rcx → reg ≠ .r11 →
        u.regValue reg = entry.context.get reg := fun reg h1 _ _ => uOther reg h1
    have cRes : c.result = some v.toInt := call_result_of_reply_rax call curS pending uTask uRax
    have nsmObs : installed.nsm.observe e = ([], []) := nsm_silent uNsm
    obtain ⟨sessEq, valEq, attEq, actEq, truncEq, _⟩ :=
      write_neg_reply_fields phase idle short outNil nsmObs call pid nr callFileEq target nzArg3 cRes vNeg
        (fun h => vNoRetry (by apply BitVec.toInt_inj.mp; simpa using h))
    have pendShort : (monAt installed (h ++ [e])).session.pending.size < 8 := by rw [sessEq]; exact short
    have cuts := weights_ret_cuts (w := w) (answers := answers) (.inl rfl) uSel uRIP uTask uGateByte pendShort
    have imagesU : Control.ImageLayout (h ++ [e]) u := by
      obtain ⟨arg, cfg, choice, space0, boot, atVM, bound, map⟩ := layout.source
      refine ⟨fun t' lookup => ?_, arg, cfg, choice, space0, by cases h <;> exact boot,
        by simpa only [KernelData.space?, uSpaces] using atVM, uBack ▸ bound, by simpa only [uBack] using map⟩
      obtain rfl := Option.some.inj (uTask.symm.trans lookup)
      exact layout.taskSpace task found
    have privU : Control.PrivateWrites u.external := by
      refine ⟨fun sp0 p => oldPriv.anonymous sp0 (by simpa only [KernelData.space?, uSpaces] using p),
        fun sp0 p a m bp l w b mem => oldPriv.disjoint sp0 (by simpa only [KernelData.space?, uSpaces] using p)
          a m bp l w b (by simpa only [uFs] using mem)⟩
    have refU := weights_ret_refinement inv mi' (.inl rfl) site call pid (.inl nr) esNil curS found uExt
      (by rw [rK]) (by rw [rK]) (by rw [rK]) uSel uRIP uSetup uReady imagesU (uBack ▸ Nat.le_refl _)
      uGateByte privU attEq
    have edgeFacts : EdgeFacts installed e :=
      ⟨onlyModelFile_unchanged inv call pid uFs uBack, mi.engineSockets, mi'.engineSockets,
        tty_empty_of_eq uTtys, fun c' hc' => Option.some.inj (call.symm.trans hc') ▸ writerPolicy.2, execStdio⟩
    have facts : SessionStepFacts h w e :=
      ⟨edgeFacts, by simpa [List.filter_append, call, nr, e] using inv.endpoint.channels.count,
        fun seen => (noSeen' seen).elim, fun seen => (noSeen seen).elim, refU⟩
    have effect := SessionStepEffect inv mi (fun _ _ _ => miU) step outNil nsmObs
      (weights_reply_inputs call pid (.inl nr) ((Files.actor_of_call call).trans (congrArg some pid)) noExit nsmObs)
      (weights_reply_sockets call (.inl nr) callFileEq target outNil)
      attEq actEq truncEq (by rw [valEq, inv.endpoint.monitor]) (fun _ => pendShort) cuts facts
      (fun plan => .notSending plan (by simp [phase]))
    have frames : framesAt installed (h ++ [e]) = framesAt installed h := by
      simp [framesAt, sessionFrames, vsockOut, history, List.filterMap_append, List.flatMap_append, e, outNil]
    refine ⟨?_, esNil, uSel, uRIP, uGateByte, uOtherReg, .inl ⟨uRax ▸ vNeg, uRax ▸ vNoRetry⟩⟩
    unfold GatePost; rw [step]
    exact ⟨w, effect, .inl (by simp only [planned, e, frames]), fun bad => (bad (by rw [nsmObs])).elim⟩
  · -- ARM 2: `¬ FileSizeExceeded` regular write via `VM.write_regular_every`!
    obtain ⟨regCtx, ready⟩ := checks.ready inv failed
    rcases VM.write_regular_every ready answers (cpu := Engine.cpuInfo P) with ⟨_, bad⟩ | ⟨v, next, obs, doneEq⟩
    · have h1 : Syscalls.execute s.external Write.number c.args answers (Engine.cpuInfo P) = .ok r := hdis1
      rw [h1] at bad; cases bad
    · have h1 : Syscalls.execute s.external Write.number c.args answers (Engine.cpuInfo P) = .ok r := hdis1
      obtain rfl := Except.ok.inj (doneEq.symm.trans h1)
      obtain ⟨choice, _, vEq, nextEq⟩ := obs
      have hreadPos : 0 < regCtx.readablePrefix := by
        have hbuf : file.buffer = 0x4510c0 + fb := by
          rw [checks.buffer, arg2, BitVec.toNat_add, BitVec.toNat_ofNat]
          have : (0x4510c0 : BitVec 64).toNat = 0x4510c0 := rfl
          rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmem1 : memory s pid1 file.buffer 1 = some (plain.extract fb (fb + 1)) := by
          rw [hbuf]; exact bytesAt_extract_sub plainAt (by rw [plainSize]; omega)
        have hspS : s.external.space? task.space = some file.space := by
          have := checks.selected
          simp only [KernelData.currentSpace?, KernelData.currentTask?, curS, found, Option.bind_some] at this
          exact this
        unfold memory at hmem1
        simp only [found, hspS, bind, Option.bind, guard, pure, Pure.pure, Alternative.failure, failure] at hmem1
        by_cases hlen1 : (file.space.readPrefix s.external.backing .read file.buffer 1).bytes.length = 1
        · have htake := VM.readPrefix_take file.space s.external.backing .read 1 file.request file.buffer
            (by rw [checks.count]; omega)
          have h1 : ((file.space.readPrefix s.external.backing .read file.buffer file.request).bytes.take 1).length = 1 := by
            rw [← htake, hlen1]
          rw [List.length_take] at h1
          rw [regCtx.readablePrefix_eq]
          have hle : 1 ≤ (file.space.readPrefix s.external.backing .read file.buffer file.request).bytes.length := by
            omega
          exact hle
        · simp [hlen1] at hmem1
      have hNotZero : FileWriteResult.ofChoice choice ≠ .unchanged 0 := by
        cases choice with
        | failedBeforeTransfer err =>
          have hne0 : err.toErrno.result ≠ 0 := by cases err <;> decide
          simp only [FileWriteResult.ofChoice]
          split <;> intro h
          · cases h
          · exact hne0 (FileWriteResult.unchanged.inj h)
        | transferred tr =>
          simp only [FileWriteResult.ofChoice]
          split
          · rename_i hz
            exfalso
            rcases tr.count.allowedOfZero hz with hreq0 | hpre0
            · have : file.request = 0 := hreq0
              rw [checks.count] at this; omega
            · have heq := VM.writeRegular_unique tr.regular regCtx
              rw [heq] at hpre0; omega
          · intro h; cases h
        | stoppedDuringTransfer st =>
          simp only [FileWriteResult.ofChoice]
          split <;> intro h <;> cases h
      cases hres : FileWriteResult.ofChoice choice with
      | unchanged val =>
        have hErr : ∃ err : WriteError, val = err.toErrno.result := by
          cases choice with
          | failedBeforeTransfer err =>
            simp only [FileWriteResult.ofChoice] at hres
            split at hres <;> cases hres; exact ⟨err, rfl⟩
          | transferred tr =>
            simp only [FileWriteResult.ofChoice] at hres
            split at hres <;> cases hres
            exact (hNotZero (by simp [FileWriteResult.ofChoice, *])).elim
          | stoppedDuringTransfer st =>
            simp only [FileWriteResult.ofChoice] at hres
            split at hres <;> cases hres
        obtain ⟨err, rfl⟩ := hErr
        have vNeg : err.toErrno.result.toInt < 0 := by cases err <;> decide
        have vNoRetry : err.toErrno.result ≠ -4 := by cases err <;> decide
        have nextK : next = s.external := by rw [nextEq, hres]; rfl
        have vVal : v = err.toErrno.result := by rw [vEq, hres]; rfl
        subst vVal
        obtain ⟨cPend, uResumed, esEq, uSel, uRIP, uSetup, uReady, cTaskEq, _, uRax, uOther⟩ :=
          weights_reply_proc (retPC := 0x400170) inv mi found phaseS setupS procReady fromIssue (by decide)
            pending ranCaller rfl (by rw [nextK]) step
        have esNil : es = [] := esEq
        have outNil : es.filterMap installed.vsock.output = [] := by rw [esNil]; rfl
        have noExit : ∀ ev ∈ es, ∀ p st, ev ≠ .exit p st := by rw [esNil]; intro _ h; cases h
        have uExt : u.external = next.setTask pid1 {task with phase := .user} := by
          rw [uResumed]; simp [Engine.resumeSyscall, cTaskEq]
        have uTask : u.external.task? pid1 = some {task with phase := .user} := by simp [uExt, task?_setTask]
        have uNsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt, nextK]; rfl
        have uFs : u.external.fileSystem = s.external.fileSystem := by rw [uExt, nextK]; rfl
        have uBack : u.external.backing = s.external.backing := by rw [uExt, nextK]; rfl
        have uTtys : u.external.ttys = s.external.ttys := by rw [uExt, nextK]; rfl
        have uSpaces : u.external.spaces = s.external.spaces := by rw [uExt, nextK]; rfl
        have uGateByte (a : Nat) : Control.gateByte u a = Control.gateByte s a := by
          simp only [Control.gateByte, uTask, found, KernelData.space?, uSpaces, uBack, bind, Option.bind]
        have uOtherReg : ∀ reg : X86.Syntax.Reg, reg ≠ .rax → reg ≠ .rcx → reg ≠ .r11 →
            u.regValue reg = entry.context.get reg := fun reg h1 _ _ => uOther reg h1
        have cRes : c.result = some err.toErrno.result.toInt := call_result_of_reply_rax call curS pending uTask uRax
        have nsmObs : installed.nsm.observe e = ([], []) := nsm_silent uNsm
        obtain ⟨sessEq, valEq, attEq, actEq, truncEq, _⟩ :=
          write_neg_reply_fields phase idle short outNil nsmObs call pid nr callFileEq target nzArg3 cRes vNeg
            (fun h => vNoRetry (by apply BitVec.toInt_inj.mp; simpa using h))
        have pendShort : (monAt installed (h ++ [e])).session.pending.size < 8 := by rw [sessEq]; exact short
        have cuts := weights_ret_cuts (w := w) (answers := answers) (.inl rfl) uSel uRIP uTask uGateByte pendShort
        have imagesU : Control.ImageLayout (h ++ [e]) u := by
          obtain ⟨arg, cfg, choice', space0, boot, atVM, bound, map⟩ := layout.source
          refine ⟨fun t' lookup => ?_, arg, cfg, choice', space0, by cases h <;> exact boot,
            by simpa only [KernelData.space?, uSpaces] using atVM, uBack ▸ bound, by simpa only [uBack] using map⟩
          obtain rfl := Option.some.inj (uTask.symm.trans lookup)
          exact layout.taskSpace task found
        have privU : Control.PrivateWrites u.external := by
          refine ⟨fun sp0 p => oldPriv.anonymous sp0 (by simpa only [KernelData.space?, uSpaces] using p),
            fun sp0 p a m bp l w b mem => oldPriv.disjoint sp0 (by simpa only [KernelData.space?, uSpaces] using p)
              a m bp l w b (by simpa only [uFs] using mem)⟩
        have refU := weights_ret_refinement inv mi' (.inl rfl) site call pid (.inl nr) esNil curS found uExt
          (by rw [nextK]) (by rw [nextK]) (by rw [nextK]) uSel uRIP uSetup uReady imagesU (uBack ▸ Nat.le_refl _)
          uGateByte privU attEq
        have edgeFacts : EdgeFacts installed e :=
          ⟨onlyModelFile_unchanged inv call pid uFs uBack, mi.engineSockets, mi'.engineSockets,
            tty_empty_of_eq uTtys, fun c' hc' => Option.some.inj (call.symm.trans hc') ▸ writerPolicy.2, execStdio⟩
        have facts : SessionStepFacts h w e :=
          ⟨edgeFacts, by simpa [List.filter_append, call, nr, e] using inv.endpoint.channels.count,
            fun seen => (noSeen' seen).elim, fun seen => (noSeen seen).elim, refU⟩
        have effect := SessionStepEffect inv mi (fun _ _ _ => miU) step outNil nsmObs
          (weights_reply_inputs call pid (.inl nr) ((Files.actor_of_call call).trans (congrArg some pid)) noExit nsmObs)
          (weights_reply_sockets call (.inl nr) callFileEq target outNil)
          attEq actEq truncEq (by rw [valEq, inv.endpoint.monitor]) (fun _ => pendShort) cuts facts
          (fun plan => .notSending plan (by simp [phase]))
        have frames : framesAt installed (h ++ [e]) = framesAt installed h := by
          simp [framesAt, sessionFrames, vsockOut, history, List.filterMap_append, List.flatMap_append, e, outNil]
        refine ⟨?_, esNil, uSel, uRIP, uGateByte, uOtherReg, .inl ⟨uRax ▸ vNeg, uRax ▸ vNoRetry⟩⟩
        unfold GatePost; rw [step]
        exact ⟨w, effect, .inl (by simp only [planned, e, frames]), fun bad => (bad (by rw [nsmObs])).elim⟩
      | removePrivileges val =>
        have hErr : ∃ err : WriteError, val = err.toErrno.result := by
          cases choice with
          | failedBeforeTransfer err =>
            simp only [FileWriteResult.ofChoice] at hres
            split at hres <;> cases hres; exact ⟨err, rfl⟩
          | transferred tr =>
            simp only [FileWriteResult.ofChoice] at hres
            split at hres <;> cases hres
          | stoppedDuringTransfer st =>
            simp only [FileWriteResult.ofChoice] at hres
            split at hres <;> cases hres; exact ⟨st.error, rfl⟩
        obtain ⟨err, rfl⟩ := hErr
        have vNeg : err.toErrno.result.toInt < 0 := by cases err <;> decide
        have vNoRetry : err.toErrno.result ≠ -4 := by cases err <;> decide
        have nextK : next = s.external.removeFilePrivileges 7 file.credentials := by
          rw [nextEq, hres]; unfold FileWriteResult.kernel; rw [hfile7]
        have vVal : v = err.toErrno.result := by rw [vEq, hres]; rfl
        subst vVal
        have ro : Files.modelReadOnly s.external := by
          intro md0 hmd0
          exact (Files.shape_before_pid1_call inv call pid).model md0 hmd0 |>.2.1
        obtain ⟨st', fr'⟩ := Files.weights_strip_frame storage ro file.credentials
        have rTasks : next.tasks = s.external.tasks := by rw [nextK]; rfl
        have rProcs : next.processes = s.external.processes := by rw [nextK]; rfl
        have rSpaces : next.spaces = s.external.spaces := by rw [nextK]; rfl
        have rBack : next.backing = s.external.backing := by rw [nextK]; rfl
        have rNsm : next.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [nextK]; rfl
        have rTtys : next.ttys = s.external.ttys := by rw [nextK]; rfl
        have rPages : next.fileSystem.pages = s.external.fileSystem.pages := by rw [nextK]; rfl
        obtain ⟨cPend, uResumed, esEq, uSel, uRIP, uSetup, uReady, cTaskEq, _, uRax, uOther⟩ :=
          weights_reply_proc (retPC := 0x400170) inv mi found phaseS setupS procReady fromIssue (by decide)
            pending ranCaller rfl rTasks step
        have esNil : es = [] := esEq
        have outNil : es.filterMap installed.vsock.output = [] := by rw [esNil]; rfl
        have noExit : ∀ ev ∈ es, ∀ p st, ev ≠ .exit p st := by rw [esNil]; intro _ h; cases h
        have uExt : u.external = next.setTask pid1 {task with phase := .user} := by
          rw [uResumed]; simp [Engine.resumeSyscall, cTaskEq]
        have uTask : u.external.task? pid1 = some {task with phase := .user} := by simp [uExt, task?_setTask]
        have uNsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt]; exact rNsm
        have uBack : u.external.backing = s.external.backing := by rw [uExt]; exact rBack
        have uTtys : u.external.ttys = s.external.ttys := by rw [uExt]; exact rTtys
        have uSpaces : u.external.spaces = s.external.spaces := by rw [uExt]; exact rSpaces
        have uGateByte (a : Nat) : Control.gateByte u a = Control.gateByte s a := by
          simp only [Control.gateByte, uTask, found, KernelData.space?, uSpaces, uBack, bind, Option.bind]
        have uOtherReg : ∀ reg : X86.Syntax.Reg, reg ≠ .rax → reg ≠ .rcx → reg ≠ .r11 →
            u.regValue reg = entry.context.get reg := fun reg h1 _ _ => uOther reg h1
        have cRes : c.result = some err.toErrno.result.toInt := call_result_of_reply_rax call curS pending uTask uRax
        have nsmObs : installed.nsm.observe e = ([], []) := nsm_silent uNsm
        obtain ⟨sessEq, valEq, attEq, actEq, truncEq, _⟩ :=
          write_neg_reply_fields phase idle short outNil nsmObs call pid nr callFileEq target nzArg3 cRes vNeg
            (fun h => vNoRetry (by apply BitVec.toInt_inj.mp; simpa using h))
        have pendShort : (monAt installed (h ++ [e])).session.pending.size < 8 := by rw [sessEq]; exact short
        have cuts := weights_ret_cuts (w := w) (answers := answers) (.inl rfl) uSel uRIP uTask uGateByte pendShort
        have imagesU : Control.ImageLayout (h ++ [e]) u := by
          obtain ⟨arg, cfg, choice', space0, boot, atVM, bound, map⟩ := layout.source
          refine ⟨fun t' lookup => ?_, arg, cfg, choice', space0, by cases h <;> exact boot,
            by simpa only [KernelData.space?, uSpaces] using atVM, uBack ▸ bound, by simpa only [uBack] using map⟩
          obtain rfl := Option.some.inj (uTask.symm.trans lookup)
          exact layout.taskSpace task found
        have privU : Control.PrivateWrites u.external := by
          refine ⟨fun sp0 p => oldPriv.anonymous sp0 (by simpa only [KernelData.space?, uSpaces] using p),
            fun sp0 p a m bp l w b mem => oldPriv.disjoint sp0 (by simpa only [KernelData.space?, uSpaces] using p)
              a m bp l w b (by simpa only [uExt, KernelData.setTask, rPages] using mem)⟩
        have refU := weights_ret_refinement inv mi' (.inl rfl) site call pid (.inl nr) esNil curS found uExt
          rTasks rProcs rSpaces uSel uRIP uSetup uReady imagesU (uBack ▸ Nat.le_refl _)
          uGateByte privU attEq
        have onlyModel : OnlyModelFile e :=
          Files.weights_onlyModelFile_of_boot_pages inv call pid writerPolicy.1
            (nextK ▸ fr') (nextK ▸ st') ⟨by rw [uExt]; rfl, fun _ _ _ _ => by rw [uExt]; rfl⟩
        have edgeFacts : EdgeFacts installed e :=
          ⟨onlyModel, mi.engineSockets, mi'.engineSockets,
            tty_empty_of_eq uTtys, fun c' hc' => Option.some.inj (call.symm.trans hc') ▸ writerPolicy.2, execStdio⟩
        have facts : SessionStepFacts h w e :=
          ⟨edgeFacts, by simpa [List.filter_append, call, nr, e] using inv.endpoint.channels.count,
            fun seen => (noSeen' seen).elim, fun seen => (noSeen seen).elim, refU⟩
        have effect := SessionStepEffect inv mi (fun _ _ _ => miU) step outNil nsmObs
          (weights_reply_inputs call pid (.inl nr) ((Files.actor_of_call call).trans (congrArg some pid)) noExit nsmObs)
          (weights_reply_sockets call (.inl nr) callFileEq target outNil)
          attEq actEq truncEq (by rw [valEq, inv.endpoint.monitor]) (fun _ => pendShort) cuts facts
          (fun plan => .notSending plan (by simp [phase]))
        have frames : framesAt installed (h ++ [e]) = framesAt installed h := by
          simp [framesAt, sessionFrames, vsockOut, history, List.filterMap_append, List.flatMap_append, e, outNil]
        refine ⟨?_, esNil, uSel, uRIP, uGateByte, uOtherReg, .inl ⟨uRax ▸ vNeg, uRax ▸ vNoRetry⟩⟩
        unfold GatePost; rw [step]
        exact ⟨w, effect, .inl (by simp only [planned, e, frames]), fun bad => (bad (by rw [nsmObs])).elim⟩
      | written n =>
        obtain ⟨nPos, nLeBound⟩ := VM.fileWrite_bounded hres regCtx
        have nLeReq : n ≤ chunkSize j - fb := by
          have hb : regCtx.bound ≤ file.request := by rw [regCtx.bound_eq]; exact Nat.min_le_left _ _
          have : n ≤ file.request := Nat.le_trans nLeBound hb
          rwa [checks.count, remEq] at this
        have vVal : v = BitVec.ofNat 64 n := by rw [vEq, hres]; rfl
        subst vVal
        obtain ⟨bytesLen, b', pages', nextForm, invNext, extPages, _⟩ := ready.written nPos nLeBound
        let fs' : FileSystem :=
          s.external.fileSystem.setContents 7 (.known (max regCtx.size (regCtx.effectivePosition + n)) pages')
        let k' : KernelData := { s.external with backing := b', fileSystem := fs' }
        have nextEq' : next = (k'.removeFilePrivileges 7 file.credentials).setOpenFileOffset
            file.entry.openFileId file.openFile (regCtx.effectivePosition + n) := by
          rw [nextEq, hres, nextForm, hfile7]
        have rTasks : next.tasks = s.external.tasks := by rw [nextEq']; rfl
        have rProcs : next.processes = s.external.processes := by rw [nextEq']; rfl
        have rSpaces : next.spaces = s.external.spaces := by rw [nextEq']; rfl
        have rNsm : next.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [nextEq']; rfl
        have rTtys : next.ttys = s.external.ttys := by rw [nextEq']; rfl
        have rBack : next.backing = b' := by rw [nextEq']; rfl
        obtain ⟨cPend, uResumed, esEq, uSel, uRIP, uSetup, uReady, cTaskEq, _, uRax, uOther⟩ :=
          weights_reply_proc (retPC := 0x400170) inv mi found phaseS setupS procReady fromIssue (by decide)
            pending ranCaller rfl rTasks step
        have esNil : es = [] := esEq
        have outNil : es.filterMap installed.vsock.output = [] := by rw [esNil]; rfl
        have noExit : ∀ ev ∈ es, ∀ p st, ev ≠ .exit p st := by rw [esNil]; intro _ h; cases h
        have uExt : u.external = next.setTask pid1 {task with phase := .user} := by
          rw [uResumed]; simp [Engine.resumeSyscall, cTaskEq]
        have uTask : u.external.task? pid1 = some {task with phase := .user} := by simp [uExt, task?_setTask]
        have uNsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt]; exact rNsm
        have uTtys : u.external.ttys = s.external.ttys := by rw [uExt]; exact rTtys
        have uSpaces : u.external.spaces = s.external.spaces := by rw [uExt]; exact rSpaces
        have uBack : u.external.backing = b' := by rw [uExt]; exact rBack
        have hreadByteEq : ∀ (sp : AddressSpace), s.external.space? task.space = some sp →
            ∀ a, sp.readByte? b' .read a = sp.readByte? s.external.backing .read a := by
          intro sp hsp a
          have hmb := ready.frame.mapped_bytes extPages hsp a
          unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location at hmb
          cases hresA : sp.resolve a with
          | none => simp [AddressSpace.readByte?, hresA]
          | some tup =>
            rcases tup with ⟨m', p', off'⟩
            simp only [AddressSpace.readByte?, hresA, bind, Option.bind, Option.map_some] at hmb ⊢
            split
            · exact congrArg some hmb
            · rfl
        have uGateByte (a : Nat) : Control.gateByte u a = Control.gateByte s a := by
          simp only [Control.gateByte, uTask, found, KernelData.space?, uSpaces, uBack, bind, Option.bind]
          cases hsp : s.external.spaces.get? task.space with
          | none => rfl
          | some sp =>
            dsimp only
            split
            · exact hreadByteEq sp (by simpa only [KernelData.space?] using hsp) a
            · rfl
        have uOtherReg : ∀ reg : X86.Syntax.Reg, reg ≠ .rax → reg ≠ .rcx → reg ≠ .r11 →
            u.regValue reg = entry.context.get reg := fun reg h1 _ _ => uOther reg h1
        have nLt63 : n < 2 ^ 63 := by omega
        have cRes : c.result = some (Int.ofNat n) := by
          have h1 := call_result_of_reply_rax call curS pending uTask uRax
          rw [h1]
          congr 1
          unfold BitVec.toInt
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
          rfl
        have nsmObs : installed.nsm.observe e = ([], []) := nsm_silent uNsm
        have arg2ToNat : c.args.arg2.toNat = 0x4510c0 + fb := by
          rw [arg2, BitVec.toNat_add, BitVec.toNat_ofNat]
          have : (0x4510c0 : BitVec 64).toNat = 0x4510c0 := rfl
          rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have memEq : memory s pid1 c.args.arg2.toNat n = some (plain.extract fb (fb + n)) := by
          rw [arg2ToNat]; exact bytesAt_extract_sub plainAt (by rw [plainSize]; omega)
        obtain ⟨monUpd, valEq, attEq, actEq, truncEq, _⟩ :=
          write_pos_reply_fields phase idle short outNil nsmObs call pid nr callFileEq target nzArg3 cRes nPos
            actBack (by rw [fbEq, plainSize]; omega) (by rw [fbEq]; exact offEq) (by rw [fbEq]; exact memEq)
        have pendShort : (monAt installed (h ++ [e])).session.pending.size < 8 := by
          by_cases hd : fb + n = chunkSize j ∧ j + 1 < chunkCount
          · have h1 : (monAt installed h).fileBytes + n = plain.size ∧ j + 1 < chunkCount := by
              rw [fbEq, plainSize]; exact hd
            rw [ite_eq_left h1] at monUpd; rw [monUpd.1]; exact short
          · have h1 : ¬ ((monAt installed h).fileBytes + n = plain.size ∧ j + 1 < chunkCount) := by
              rw [fbEq, plainSize]; exact hd
            rw [ite_eq_right h1] at monUpd; rw [monUpd.1]; exact short
        have cuts := weights_ret_cuts (w := w) (answers := answers) (.inl rfl) uSel uRIP uTask uGateByte pendShort
        have imagesU : Control.ImageLayout (h ++ [e]) u := by
          obtain ⟨arg, cfg, choice', space0, boot, atVM, bound, map⟩ := layout.source
          refine ⟨fun t' lookup => ?_, arg, cfg, choice', space0, by cases h <;> exact boot,
            by simpa only [KernelData.space?, uSpaces] using atVM,
            Nat.le_trans bound (uBack ▸ extPages.grows), fun seg hseg off hoff => ?_⟩
          · obtain rfl := Option.some.inj (uTask.symm.trans lookup)
            exact layout.taskSpace task found
          · obtain ⟨hm, hr⟩ := map seg hseg off hoff
            refine ⟨hm, fun nw hsz => ?_⟩
            rw [uBack]
            have hsp0 : s.external.space? task.space = some space0 := by
              rw [layout.taskSpace task found]; exact atVM
            exact (hreadByteEq space0 hsp0 (seg.vaddr + off)).trans (hr nw hsz)
        have privU : Control.PrivateWrites u.external := by
          refine ⟨fun sp0 p => oldPriv.anonymous sp0 (by simpa only [KernelData.space?, uSpaces] using p),
            fun sp0 p a m bp lookup write back mem => ?_⟩
          have sp0S : s.external.space? ⟨0⟩ = some sp0 := by simpa only [KernelData.space?, uSpaces] using p
          have bpLt : bp < s.external.backing.nextPage := parent_page_below_cursor inv sp0S lookup back
          have mem' : bp ∈ next.fileSystem.pages := by simpa only [uExt, KernelData.setTask] using mem
          obtain ⟨⟨fid, cont⟩, hmemC, hbpC⟩ := List.mem_flatMap.mp mem'
          have hgetC := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmemC
          by_cases hfid : fid = 7
          · subst hfid
            have hc7 : next.fileSystem.contents.get? 7 =
                some (.known (max regCtx.size (regCtx.effectivePosition + n)) pages') := by
              rw [nextEq']; simp [k', fs', KernelData.setOpenFileOffset, KernelData.removeFilePrivileges,
                FileSystem.setContents]
            have hcontEq : cont = .known (max regCtx.size (regCtx.effectivePosition + n)) pages' :=
              Option.some.inj (hgetC.symm.trans hc7)
            subst hcontEq
            obtain ⟨⟨pgIdx, pgId⟩, hmemP, rfl⟩ := List.mem_map.mp hbpC
            have hgetP : pages'[pgIdx]? = some pgId := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmemP
            rcases extPages.fresh hgetP with hold | hge
            · apply oldPriv.disjoint sp0 sp0S a m pgId lookup write back
              exact List.mem_flatMap.mpr ⟨(7, .known regCtx.size regCtx.pages),
                Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (hfile7 ▸ regCtx.contentsPresent),
                List.mem_map.mpr ⟨(pgIdx, pgId), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hold, rfl⟩⟩
            · exact (Nat.not_le_of_gt bpLt hge).elim
          · have hcontS : s.external.fileSystem.contents.get? fid = some cont := by
              have : next.fileSystem.contents.get? fid = s.external.fileSystem.contents.get? fid := by
                rw [nextEq']; simp [k', fs', KernelData.setOpenFileOffset, KernelData.removeFilePrivileges,
                  FileSystem.setContents, Std.TreeMap.getElem?_insert, Ne.symm hfid]
              exact this.symm.trans hgetC
            exact oldPriv.disjoint sp0 sp0S a m bp lookup write back
              (List.mem_flatMap.mpr ⟨(fid, cont), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hcontS, hbpC⟩)
        have refU := weights_ret_refinement inv mi' (.inl rfl) site call pid (.inl nr) esNil curS found uExt
          rTasks rProcs rSpaces uSel uRIP uSetup uReady imagesU (uBack ▸ extPages.grows)
          uGateByte privU attEq
        have ro : Files.modelReadOnly s.external := by
          intro md0 hmd0
          exact (Files.shape_before_pid1_call inv call pid).model md0 hmd0 |>.2.1
        have hregPos : regCtx.effectivePosition = opened.offset := by
          have hsz : regCtx.size = known.size :=
            (FileContents.known.inj (Option.some.inj (regCtx.contentsPresent.symm.trans known.contentsPresent))).1
          change (if file.openFile.hasFlag OpenFlags.O_APPEND then regCtx.size else file.openFile.offset) = opened.offset
          rw [hsz]
          exact hposEq
        have effEq : (Write.effect s.external (.file file) choice).kernel = next := by
          rw [nextEq, hres]
          cases choice with
          | failedBeforeTransfer err => simp only [FileWriteResult.ofChoice] at hres; split at hres <;> cases hres
          | transferred tr =>
            simp only [FileWriteResult.ofChoice] at hres
            split at hres
            · cases hres
            · rename_i hnz
              cases hres
              have heq := VM.writeRegular_unique tr.regular regCtx
              subst heq
              have hbytes : writeTransferBytes s.external file.toTransfer tr.count.val =
                  (file.space.readPrefix s.external.backing .read file.buffer file.request).bytes.take tr.count.val := by
                apply VM.readPrefix_take
                exact Nat.le_trans tr.count.bounded (tr.regular.bound_eq ▸ Nat.min_le_left _ _)
              simp only [Write.effect, Files.file_write_eq, ite_eq_right hnz, FileWriteResult.kernel]
              rw [hbytes]; rfl
          | stoppedDuringTransfer st =>
            simp only [FileWriteResult.ofChoice] at hres
            split at hres
            · cases hres
            · rename_i hnz
              cases hres
              have heq := VM.writeRegular_unique st.regular regCtx
              subst heq
              have hbytes : writeTransferBytes s.external file.toTransfer st.written.val =
                  (file.space.readPrefix s.external.backing .read file.buffer file.request).bytes.take st.written.val := by
                apply VM.readPrefix_take
                exact Nat.le_trans st.written.property (st.regular.bound_eq ▸ Nat.min_le_left _ _)
              simp only [Write.effect, Files.file_write_eq, ite_eq_right hnz, FileWriteResult.kernel]
              rw [hbytes]; rfl
        obtain ⟨storageNext, frameNext⟩ := Files.weights_write_effect storage ro file hfile7 choice (fun r0 n0 _ _ hval => by
          have heq := VM.writeRegular_unique r0 regCtx
          subst heq
          have hn0 : n0 = n := by
            have hve : (Write.effect s.external (.file file) choice).value = BitVec.ofNat 64 n := by
              cases choice with
              | failedBeforeTransfer err => simp only [FileWriteResult.ofChoice] at hres; split at hres <;> cases hres
              | transferred tr =>
                simp only [FileWriteResult.ofChoice] at hres
                split at hres
                · cases hres
                · rename_i hnz; cases hres; simp [Write.effect, Files.file_write_eq, ite_eq_right hnz]; rfl
              | stoppedDuringTransfer st =>
                simp only [FileWriteResult.ofChoice] at hres
                split at hres
                · cases hres
                · rename_i hnz; cases hres; simp [Write.effect, Files.file_write_eq, ite_eq_right hnz]; rfl
            have hnat := congrArg BitVec.toNat (hval.symm.trans hve)
            have hr0 : r0.bound ≤ file.request := by rw [r0.bound_eq]; exact Nat.min_le_left _ _
            have hn0Lt : n0 < 2 ^ 64 := by
              have : n0 ≤ chunkSize j - fb := by
                have := Nat.le_trans ‹n0 ≤ r0.bound› hr0; rwa [checks.count, remEq] at this
              omega
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn0Lt, Nat.mod_eq_of_lt (by omega)] at hnat
            exact hnat
          rw [hn0, hregPos, offEq]
          exact Receive.weights_write_end_bound jBound rfl (by omega) nLeReq)
        rw [effEq] at storageNext frameNext
        have onlyModel : OnlyModelFile e :=
          Files.weights_onlyModelFile_of_boot_pages inv call pid writerPolicy.1
            frameNext storageNext ⟨by rw [uExt]; rfl, fun _ _ _ _ => by rw [uExt]; rfl⟩
        have edgeFacts : EdgeFacts installed e :=
          ⟨onlyModel, mi.engineSockets, mi'.engineSockets,
            tty_empty_of_eq uTtys, fun c' hc' => Option.some.inj (call.symm.trans hc') ▸ writerPolicy.2, execStdio⟩
        have facts : SessionStepFacts h w e :=
          ⟨edgeFacts, by simpa [List.filter_append, call, nr, e] using inv.endpoint.channels.count,
            fun seen => (noSeen' seen).elim, fun seen => (noSeen seen).elim, refU⟩
        have effect := SessionStepEffect inv mi (fun _ _ _ => miU) step outNil nsmObs
          (weights_reply_inputs call pid (.inl nr) ((Files.actor_of_call call).trans (congrArg some pid)) noExit nsmObs)
          (weights_reply_sockets call (.inl nr) callFileEq target outNil)
          attEq actEq truncEq (by rw [valEq, inv.endpoint.monitor]) (fun _ => pendShort) cuts facts
          (fun plan => .notSending plan (by simp [phase]))
        have frames : framesAt installed (h ++ [e]) = framesAt installed h := by
          simp [framesAt, sessionFrames, vsockOut, history, List.filterMap_append, List.flatMap_append, e, outNil]
        have uMd7 : ∃ md', u.external.fileSystem.metadata.get? 7 = some md' := by
          refine ⟨md, ?_⟩
          rw [uExt]; change next.fileSystem.metadata.get? 7 = some md
          rw [frameNext.metadata 7]; exact mdFound
        have uFileWriteInv : VM.FileWriteInvariant u.external 7
            (max regCtx.size (regCtx.effectivePosition + n)) pages' := by
          have invNext' : VM.FileWriteInvariant next 7 (max regCtx.size (regCtx.effectivePosition + n)) pages' := by
            simpa only [nextEq, hres, hfile7] using invNext
          exact invNext'.congr (by rw [uExt]; rfl) (by rw [uExt]; rfl) (by rw [uExt]; rfl)
        have uStorage : Files.WeightsStorage 222 u.external := by
          rw [uExt]; exact ⟨storageNext.cursor, storageNext.contents⟩
        have uFd : descriptorFile? u pid1 fd = some {opened with offset := j * chunkSize 0 + (fb + n)} := by
          have hft : u.external.fileTables = s.external.fileTables := by rw [uExt, nextEq']; rfl
          have hof : u.external.openFiles.openFiles.get? file.entry.openFileId =
              some {file.openFile with offset := regCtx.effectivePosition + n} := by
            rw [uExt, nextEq']
            simp [KernelData.setTask, KernelData.setOpenFileOffset, OpenFileTable.insert]
          have htabS : s.external.fileTable? task.fileTable = some table := by
            have := checks.tableFound
            simp only [KernelData.currentFileTable?, KernelData.currentTask?, curS, found, Option.bind_some] at this
            exact this
          have hdescEq : file.descriptor = fd := checks.descriptor.trans fd32
          have hdescP : table.descriptors.get? fd = some file.entry := by
            rw [Std.TreeMap.get?_eq_getElem?, ← hdescEq]; exact file.descriptorPresent
          have hopenEq : file.openFile = opened := by
            unfold descriptorFile? at fdOpen
            simp only [found, htabS, hdescP, bind, Option.bind] at fdOpen
            have hofP : s.external.openFiles.openFiles.get? file.entry.openFileId = some file.openFile := by
              rw [Std.TreeMap.get?_eq_getElem?]; exact file.openFilePresent
            rw [hofP] at fdOpen
            exact Option.some.inj fdOpen
          unfold descriptorFile?
          simp only [uTask, KernelData.fileTable?, hft, bind, Option.bind]
          have htabS' : s.external.fileTables.get? task.fileTable = some table := htabS
          rw [htabS']
          dsimp only
          rw [hdescP]
          dsimp only
          rw [hof, hopenEq, hregPos, offEq, Nat.add_assoc]
        obtain ⟨md', hmd'⟩ := uMd7
        refine ⟨?_, esNil, uSel, uRIP, uGateByte, uOtherReg, .inr ⟨n, md', max regCtx.size (regCtx.effectivePosition + n),
          pages', nPos, nLeReq, uRax, hmd', uFileWriteInv, uStorage, uFd, uGateByte, ?_⟩⟩
        · unfold GatePost; rw [step]
          exact ⟨w, effect, .inl (by simp only [planned, e, frames]), fun bad => (bad (by rw [nsmObs])).elim⟩
        · simpa only [fbEq, plainSize] using monUpd

theorem weights_write_reply_post
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    {h s w u es answers c task entry kw keys j fd opened md sz ps} {plain : ByteArray} {fb : Nat}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (site : gateSite h s (.reply answers) = .weights)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 1)
    (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
      ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x40016e ∧
      entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
    (noChild : ProcessDomain s.external none)
    (jBound : j < chunkCount)
    (plainSize : plain.size = chunkSize j)
    (fbLt : fb < chunkSize j)
    (fdBound : fd ≤ 0x7fffffff)
    (arg1 : c.args.arg1 = BitVec.ofNat 64 fd)
    (arg2 : c.args.arg2 = 0x4510c0 + BitVec.ofNat 64 fb)
    (arg3 : c.args.arg3 = BitVec.ofNat 64 (chunkSize j - fb))
    (fdOpen : descriptorFile? s pid1 fd = some opened)
    (target : opened.target = .file 7)
    (writable : opened.Writable)
    (offEq : opened.offset = j * chunkSize 0 + fb)
    (mdFound : s.external.fileSystem.metadata.get? 7 = some md)
    (fileWriteInv : VM.FileWriteInvariant s.external 7 sz ps)
    (storage : Files.WeightsStorage 222 s.external)
    (plainAt : bytesAt s 0x4510c0 plain)
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (actBack : (monAt installed h).session.actions.back? =
      some (.writeModel j plain (j + 1 == chunkCount)))
    (fbEq : (monAt installed h).fileBytes = fb) :
    GatePost .weights h s w (.reply answers) ∧
    es = [] ∧ Control.selected u ∧ u.RIP = 0x400170 ∧
    (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
    (∀ r : X86.Syntax.Reg, r ≠ .rax → r ≠ .rcx → r ≠ .r11 →
      u.regValue r = entry.context.get r) ∧
    ((u.regValue .rax).toInt < 0 ∧ u.regValue .rax ≠ -4 ∨
     ∃ n md' sz' ps', 0 < n ∧ n ≤ chunkSize j - fb ∧
       u.regValue .rax = BitVec.ofNat 64 n ∧
       u.external.fileSystem.metadata.get? 7 = some md' ∧
       VM.FileWriteInvariant u.external 7 sz' ps' ∧
       Files.WeightsStorage 222 u.external ∧
       descriptorFile? u pid1 fd = some {opened with offset := j * chunkSize 0 + (fb + n)} ∧
       (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
       (if fb + n = chunkSize j ∧ j + 1 < chunkCount then
          (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session =
            {(monAt installed h).session with phase := .weights kw keys (j + 1)} ∧
          (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).fileBytes = 0
        else
          (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session = (monAt installed h).session ∧
          (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).fileBytes = fb + n)) :=
  weights_write_reply_post_at inv mi (machineStep inv mi step) step site call pid nr found phaseS setupS procReady fromIssue noChild jBound plainSize fbLt fdBound arg1 arg2 arg3 fdOpen target writable offEq mdFound fileWriteInv storage plainAt phase actBack fbEq

/-! ### `close` reply kernel (`0x400232 -> 0x400234`) -/

/-- For a regular file `.file 7`, `close` never hits `pipeReleaseGap?` and emits no events. -/
private theorem close_file7_dispatch_facts {s : KernelState} {raw : RawArguments} {answers cpu r}
    (noKvm : VM.NoKvm s.external)
    (cur : s.external.current = some pid1) {task : Task} (found : s.external.task? pid1 = some task)
    {opened : OpenFile} (fdOpen : descriptorFile? s pid1 (raw.arg1.setWidth 32).toNat = some opened)
    (target : opened.target = .file 7)
    (ran : Syscalls.execute s.external 3 raw answers cpu = .ok r) :
    (∃ v, r.outcome = .returns v) ∧ r.events = [] ∧
      r.kernel.fileSystem = s.external.fileSystem ∧ r.kernel.tasks = s.external.tasks ∧
      r.kernel.processes = s.external.processes ∧ r.kernel.spaces = s.external.spaces ∧
      r.kernel.backing = s.external.backing ∧ r.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      r.kernel.ttys = s.external.ttys := by
  have hcurTask : s.external.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at fdOpen
  obtain ⟨t', ht', table, htab, entry, hent, hofd⟩ := fdOpen
  obtain rfl := Option.some.inj (found.symm.trans ht')
  have hcurTab : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?, hcurTask, htab]
  have hopen : ∀ ent', table.descriptors.get? (raw.arg1.setWidth 32).toNat = some ent' →
      (s.external.openFiles.openFiles.get? ent'.openFileId).isSome = true ∧
        VM.QuietCloseFile (s.external.modifyFileTable task.fileTable (·.erase (raw.arg1.setWidth 32).toNat))
          ent'.openFileId := by
    intro ent' hent'
    obtain rfl := Option.some.inj (hent.symm.trans hent')
    refine ⟨by rw [hofd]; rfl, ?_⟩
    constructor <;> intro opened' hget _ hbad <;>
      (simp only [KernelData.modifyFileTable] at hget; rw [hofd] at hget; cases hget; rw [target] at hbad; cases hbad)
  rcases VM.close_every (cpu := cpu) s.external raw answers task table hcurTask hcurTab hopen noKvm with
    ⟨_, bad⟩ | ⟨v, k', out, okEq⟩
  · change Syscalls.execute s.external Close.number raw answers cpu = .ok r at ran
    rw [ran] at bad; cases bad
  · change Syscalls.execute s.external Close.number raw answers cpu = .ok r at ran
    obtain rfl := Except.ok.inj (okEq.symm.trans ran)
    obtain ⟨_, htasks, hspaces, hback⟩ := out.kept noKvm
    obtain ⟨hprocs, hfs, httys⟩ := VM.close_outcome_resources noKvm out
    have hnsm : k'.drivers.nsmRequests = s.external.drivers.nsmRequests := by
      cases out with
      | badf => rfl
      | closed _ _ _ _ _ =>
        unfold VM.closeKernel
        dsimp only
        split
        · rfl
        · have hrel : ∀ (k0 : KernelData) (id : OpenFileId), VM.NoKvm k0 →
              (VM.releasedFileResources k0 id).drivers.nsmRequests = k0.drivers.nsmRequests := by
            intro k0 id hk0
            simp only [VM.releasedFileResources, VM.releaseDriver_noKvm hk0]
            repeat' split
            all_goals simp [KernelData.dropUnopenedPipes, KernelData.notifyPipeReaders, KernelData.notifyPipeWriters]
          exact hrel _ _ ⟨noKvm.files, noKvm.vms⟩
    exact ⟨⟨v, rfl⟩, rfl, hfs, htasks, hprocs, hspaces, hback, hnsm, httys⟩

set_option maxHeartbeats 1600000 in
/-- Full reply kernel for WEIGHTS' final `close(fd)` at `0x400232 -> 0x400234`.
Discharges `GatePost .weights` via `SessionStepEffect` and returns the post-reply state
at `0x400234` for the forward `SoloWeightsInv` induction. -/
theorem weights_close_reply_post_at
    {h s w u es answers c task entry kw keys j fd opened}
    (inv : Invariant installed h s w) (mi : MachineInv s) (miU : MachineInv u)
    (step : Engine.step P s (.reply answers) = .next u es)
    (site : gateSite h s (.reply answers) = .weights)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 3)
    (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
      ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x400232 ∧
      entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
    (fdBound : fd ≤ 0x7fffffff)
    (arg1 : c.args.arg1 = BitVec.ofNat 64 fd)
    (fdOpen : descriptorFile? s pid1 fd = some opened)
    (target : opened.target = .file 7)
    (lastChunk : j + 1 = chunkCount)
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (fullBytes : (monAt installed h).fileBytes = chunkSize j) :
    GatePost .weights h s w (.reply answers) ∧
    es = [] ∧ Control.selected u ∧ u.RIP = 0x400234 ∧
    (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
    (∀ r : X86.Syntax.Reg, r ≠ .rax → r ≠ .rcx → r ≠ .r11 →
      u.regValue r = entry.context.get r) := by
  let e : Edge := ⟨s, .reply answers, u, es⟩
  have mi' : MachineInv u := miU
  have fd32 : (c.args.arg1.setWidth 32).toNat = fd := by
    rw [arg1]; simp [BitVec.toNat_ofNat]; omega
  have callFileEq : e.callFile c = some opened := by
    change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some opened
    rw [pid, fd32]; exact fdOpen
  have curS : s.external.current = some pid1 := (Files.actor_of_call call).trans (congrArg some pid)
  obtain ⟨caller, pending, _, _⟩ := pendingSyscall?_of curS found phaseS
  obtain ⟨r, dispatch, _⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call pid
  have cNr : Engine.syscallNumber caller.entry.context = BitVec.ofNat 64 c.nr := by
    simp [Edge.call, curS, pending] at call; subst c; simp
  have cArgs : Engine.syscallArguments caller.entry.context = c.args := by
    simp [Edge.call, curS, pending] at call; subst c; rfl
  have hdis3 : Syscalls.execute s.external 3 c.args answers (Engine.cpuInfo P) = .ok r := by
    rw [nr] at dispatch; exact dispatch
  have ranCaller : Syscalls.execute s.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    rw [cNr, nr, cArgs]; exact hdis3
  obtain ⟨⟨v, rOut⟩, rEv, rFs, rTasks, rProcs, rSpaces, rBack, rNsm, rTtys⟩ :=
    close_file7_dispatch_facts inv.endpoint.noKvm curS found (fd32.symm ▸ fdOpen) target hdis3
  obtain ⟨cPend, uResumed, esEq, uSel, uRIP, uSetup, uReady, cTaskEq, _, uRax, uOther⟩ :=
    weights_reply_proc (retPC := 0x400234) inv mi found phaseS setupS procReady fromIssue (by decide)
      pending ranCaller rOut rTasks step
  have esNil : es = [] := esEq.trans rEv
  have outNil : es.filterMap installed.vsock.output = [] := by rw [esNil]; rfl
  have noExit : ∀ ev ∈ es, ∀ p st, ev ≠ .exit p st := by rw [esNil]; intro _ h; cases h
  have uExt : u.external = r.kernel.setTask pid1 {task with phase := .user} := by
    rw [uResumed]; simp [Engine.resumeSyscall, cTaskEq]
  have uTask : u.external.task? pid1 = some {task with phase := .user} := by simp [uExt, task?_setTask]
  have uNsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt]; exact rNsm
  have uFs : u.external.fileSystem = s.external.fileSystem := by rw [uExt]; exact rFs
  have uBack : u.external.backing = s.external.backing := by rw [uExt]; exact rBack
  have uTtys : u.external.ttys = s.external.ttys := by rw [uExt]; exact rTtys
  have uSpaces : u.external.spaces = s.external.spaces := by rw [uExt]; exact rSpaces
  have uGateByte (a : Nat) : Control.gateByte u a = Control.gateByte s a := by
    simp only [Control.gateByte, uTask, found, KernelData.space?, uSpaces, uBack, bind, Option.bind]
  have uOtherReg : ∀ reg : X86.Syntax.Reg, reg ≠ .rax → reg ≠ .rcx → reg ≠ .r11 →
      u.regValue reg = entry.context.get reg := fun reg h1 _ _ => uOther reg h1
  have cRes : c.result = some v.toInt := call_result_of_reply_rax call curS pending uTask uRax
  have nsmObs : installed.nsm.observe e = ([], []) := nsm_silent uNsm
  have idle := writing_idle phase
  have short := inv.endpoint.memory.sendPending.writing phase
  obtain ⟨pendShort, valEq, attEq, actEq, truncEq, _, _⟩ :=
    close_reply_fields phase idle short outNil nsmObs call pid nr callFileEq target lastChunk fullBytes cRes
  have cuts := weights_ret_cuts (w := w) (answers := answers) (.inr rfl) uSel uRIP uTask uGateByte pendShort
  have layout := inv.endpoint.refined.machine.images
  have oldPriv := inv.endpoint.refined.machine.privateWrites
  have imagesU : Control.ImageLayout (h ++ [e]) u := by
    obtain ⟨arg, cfg, choice', space0, boot, atVM, bound, map⟩ := layout.source
    refine ⟨fun t' lookup => ?_, arg, cfg, choice', space0, by cases h <;> exact boot,
      by simpa only [KernelData.space?, uSpaces] using atVM, uBack ▸ bound, by simpa only [uBack] using map⟩
    obtain rfl := Option.some.inj (uTask.symm.trans lookup)
    exact layout.taskSpace task found
  have privU : Control.PrivateWrites u.external := by
    refine ⟨fun sp0 p => oldPriv.anonymous sp0 (by simpa only [KernelData.space?, uSpaces] using p),
      fun sp0 p a m bp l w b mem => oldPriv.disjoint sp0 (by simpa only [KernelData.space?, uSpaces] using p)
        a m bp l w b (by simpa only [uFs] using mem)⟩
  have refU := weights_ret_refinement inv mi' (.inr rfl) site call pid (.inr nr) esNil curS found uExt
    rTasks rProcs rSpaces uSel uRIP uSetup uReady imagesU (uBack ▸ Nat.le_refl _)
    uGateByte privU attEq
  have permClose : permittedCall installed e c := by
    simp [permittedCall, pid, nr]
  have edgeFacts : EdgeFacts installed e :=
    ⟨onlyModelFile_unchanged inv call pid uFs uBack, mi.engineSockets, mi'.engineSockets,
      tty_empty_of_eq uTtys, fun c' hc' => Option.some.inj (call.symm.trans hc') ▸ permClose,
      exec_stdio_of_nr call pid (.inr nr)⟩
  have noSeen := writing_no_overflow inv phase
  have noSeen' := writing_no_overflow_snoc inv phase call (.inr nr)
  have facts : SessionStepFacts h w e :=
    ⟨edgeFacts, by simpa [List.filter_append, call, nr, e] using inv.endpoint.channels.count,
      fun seen => (noSeen' seen).elim, fun seen => (noSeen seen).elim, refU⟩
  have effect := SessionStepEffect inv mi (fun _ _ _ => miU) step outNil nsmObs
    (weights_reply_inputs call pid (.inr nr) ((Files.actor_of_call call).trans (congrArg some pid)) noExit nsmObs)
    (weights_reply_sockets call (.inr nr) callFileEq target outNil)
    attEq actEq truncEq (by rw [valEq, inv.endpoint.monitor]) (fun _ => pendShort) cuts facts
    (fun plan => .notSending plan (by simp [phase]))
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := by
    simp [framesAt, sessionFrames, vsockOut, history, List.filterMap_append, List.flatMap_append, e, outNil]
  refine ⟨?_, esNil, uSel, uRIP, uGateByte, uOtherReg⟩
  unfold GatePost; rw [step]
  exact ⟨w, effect, .inl (by simp only [planned, e, frames]), fun bad => (bad (by rw [nsmObs])).elim⟩

theorem weights_close_reply_post
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    {h s w u es answers c task entry kw keys j fd opened}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (site : gateSite h s (.reply answers) = .weights)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 3)
    (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
      ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x400232 ∧
      entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
    (fdBound : fd ≤ 0x7fffffff)
    (arg1 : c.args.arg1 = BitVec.ofNat 64 fd)
    (fdOpen : descriptorFile? s pid1 fd = some opened)
    (target : opened.target = .file 7)
    (lastChunk : j + 1 = chunkCount)
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (fullBytes : (monAt installed h).fileBytes = chunkSize j) :
    GatePost .weights h s w (.reply answers) ∧
    es = [] ∧ Control.selected u ∧ u.RIP = 0x400234 ∧
    (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
    (∀ r : X86.Syntax.Reg, r ≠ .rax → r ≠ .rcx → r ≠ .r11 →
      u.regValue r = entry.context.get r) :=
  weights_close_reply_post_at inv mi (machineStep inv mi step) step site call pid nr found phaseS setupS procReady fromIssue fdBound arg1 fdOpen target lastChunk phase fullBytes

end ProvableZdr.Gate.Proof.Receive
