import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkPipe2
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMonitor
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.ChildDescriptors
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MmapFrame
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof

/-! # A PID-1 turn keeps the sink

A PID-1 turn (`Edge.actor = some pid1`) is a reply, a run, a schedule or a resume of PID 1. A run and
a schedule keep the pipe table (`SinkRun`). A reply runs one of the PID-1 numbers that
`permittedCall` admits (`pid1Numbers`); each row keeps the sink's bytes (`KeepB`), or is a read of a
pipe that returns a count, or a write to a pipe (`RowOut`). A read of a pipe that returns a count and
a write to a pipe are the shapes the monitor rejects while the active attempt's child is outstanding
(`Excluded`, `SinkMonitor.no_pipe_read`, `SinkMonitor.no_pipe_write`).

`parentTurnKeepsSink_of` assembles `ParentTurnKeepsSink` from the rows (`RowsKeep`), the resume of
PID 1 (`ResumeKeep`) and the presence of the sink after the turn (`SinkReaderHeld`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkDispatch (KeepB PipeAt CurrentKept dispatch_keep kept_row)

/-- The PID-1 call numbers `permittedCall` admits. -/
def pid1Numbers : List Nat := [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318]

/-- What a permitted PID-1 row does to the sink: keeps its bytes, or reads a pipe and returns a
count with the caller's row unchanged, or writes a pipe. -/
inductive RowOut (sink : PipeId) (k : KernelData) (raw : RawArguments) (nr : Nat)
    (r : Syscalls.Result) : Prop
  | keep (kept : KeepB sink k r.kernel)
  | read (zero : nr = 0) (pipe : PipeAt k (raw.arg1.setWidth 32).toNat) (current : CurrentKept k r.kernel)
      (count : ∃ n : Nat, n < 2^63 ∧ r.outcome = .returns (BitVec.ofNat 64 n))
  | write (one : nr = 1) (pipe : PipeAt k (raw.arg1.setWidth 32).toNat)

/-- Row `nr` of PID 1. -/
def RowAt (nr : BitVec 64) : Prop :=
  ∀ (sink : PipeId) {s : KernelState} {raw answers cpu r}, MachineInv s →
    s.external.current = some pid1 → Syscalls.execute s.external nr raw answers cpu = .ok r →
    RowOut sink s.external raw nr.toNat r

/-- Row `nr` of PID 1 keeps the sink. -/
def KeepAt (nr : BitVec 64) : Prop :=
  ∀ (sink : PipeId) {s : KernelState} {raw answers cpu r}, MachineInv s →
    s.external.current = some pid1 → Syscalls.execute s.external nr raw answers cpu = .ok r →
    KeepB sink s.external r.kernel

/-- Every permitted PID-1 row. -/
def RowsKeep : Prop :=
  ∀ (sink : PipeId) {s : KernelState} {nr : BitVec 64} {raw answers cpu r}, MachineInv s →
    s.external.current = some pid1 → nr.toNat ∈ pid1Numbers →
    Syscalls.execute s.external nr raw answers cpu = .ok r → RowOut sink s.external raw nr.toNat r

/-- The monitor rejects these PID-1 calls while a child is outstanding: a write to a pipe, or a read
of a pipe that returns a nonnegative value. -/
def Excluded (e : Edge) : Prop :=
  ∃ c f id, e.call = some c ∧ e.callFile c = some f ∧ f.target = .pipe id ∧
    (c.nr = 1 ∨ (c.nr = 0 ∧ ∃ n, c.result = some n ∧ 0 ≤ n))

/-- A resume of PID 1 keeps the sink, or is an excluded call. -/
def ResumeKeep : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event} (_ : MachineInv s)
    (sink : PipeId), (∀ c, (Edge.mk s (.resume pid1 answers) u es).call = some c → c.nr ∈ pid1Numbers) →
    Engine.step P s (.resume pid1 answers) = .next u es → Extra.KernelStop h s →
    KeepB sink s.external u.external ∨ Excluded ⟨s, .resume pid1 answers, u, es⟩

/-- OPEN: the sink is still there after a PID-1 turn while the active attempt's child
is outstanding and has a task (PID 1 holds the read end until cleanup, the child its write end). -/
def SinkReaderHeld : Prop := ∀ {h s w d u es v i q tid sink}, Invariant installed h s w →
    SourceFacts h s → Engine.step P s d = .next u es →
    Invariant installed (h ++ [⟨s,d,u,es⟩]) u v → (Edge.mk s d u es).actor = some pid1 →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid → q.pipes[1]? = some sink → outstandingChild h = some tid →
    (∃ t, u.external.task? tid = some t) → (u.external.pipe? sink).isSome = true

/-! ## Rows -/

/-- A catalog dispatch for a relation on the result kernel and outcome that a step keeping the pipe
table and the tasks extends. -/
theorem dispatch_out {R : KernelData → Syscalls.Outcome → Prop} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      R last.kernel out)
    (close : ∀ {mid u : KernelData} {o}, R mid o → PipesEq mid u → u.tasks = mid.tasks → R u o)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : R result.kernel result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  obtain ⟨last, whole, kernel⟩ := ProvableZdr.Gate.Proof.Walk.runOutcome_ok done
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, bodyRan, rest⟩ := run_bind_ok whole
  have held := body bodyRan
  dsimp only at rest
  split at rest
  · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
    obtain ⟨same, _⟩ := run_getCurrentTask got
    subst same
    obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
    obtain ⟨o, l⟩ := Prod.mk.inj (Except.ok.inj tail)
    subst l
    rw [← o]
    obtain ⟨pe, ts⟩ := SinkDispatch.driver_pipes sweep
    exact close held pe ts
  · obtain ⟨o, l⟩ := Prod.mk.inj (Except.ok.inj rest)
    subst l
    rw [← o]
    exact held

theorem CurrentKept.of_tasks {k m u : KernelData} (h : CurrentKept k m) (same : u.tasks = m.tasks) :
    CurrentKept k u := by
  intro tid cur
  have := h tid cur
  unfold KernelData.task? at this ⊢
  rw [same]
  exact this

/-- `close` (row 3) keeps the sink. -/
theorem close_keep (sink : PipeId) {k : KernelData} {raw answers cpu r}
    (done : Syscalls.execute k 3 raw answers cpu = .ok r) : KeepB sink k r.kernel :=
  dispatch_keep (rfl : catalog.lookup 3 = some _) (fun ran => by
    obtain ⟨_, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact KeepB.of_sub (SinkWalk.close_sub _ inner)) done

/-- `mmap` (row 9) keeps the pipe table. -/
theorem mmap_keep (sink : PipeId) {k : KernelData} {raw answers cpu r}
    (done : Syscalls.execute k 9 raw answers cpu = .ok r) : KeepB sink k r.kernel :=
  dispatch_keep (rfl : catalog.lookup 9 = some _) (fun ran => by
    obtain ⟨_, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact KeepB.of_eq ((ProvableZdr.Gate.Proof.Quiet.Handlers.kept_mmapExecute _ inner).pipes rfl)) done

/-- `pipe2` (row 293) keeps the sink. -/
theorem pipe2_keep (sink : PipeId) {k : KernelData} {raw answers cpu r}
    (done : Syscalls.execute k 293 raw answers cpu = .ok r) : KeepB sink k r.kernel :=
  dispatch_keep (rfl : catalog.lookup 293 = some _) (fun ran => by
    obtain ⟨_, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact SinkPipe2.pipe2_row sink _ inner) done

/-- The permitted rows from the rows whose bodies touch descriptors of pipes and sockets. -/
theorem rows_keep_of (read : RowAt 0) (write : RowAt 1) (opened : KeepAt 2) (connect : KeepAt 42)
    (kill : KeepAt 62) : RowsKeep := by
  intro sink s nr raw answers cpu r mi current allowed done
  simp only [pid1Numbers, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain rfl : nr = 0 := BitVec.eq_of_toNat_eq h
    exact read sink mi current done
  · obtain rfl : nr = 1 := BitVec.eq_of_toNat_eq h
    exact write sink mi current done
  · obtain rfl : nr = 2 := BitVec.eq_of_toNat_eq h
    exact .keep (opened sink mi current done)
  · obtain rfl : nr = 3 := BitVec.eq_of_toNat_eq h
    exact .keep (close_keep sink done)
  · obtain rfl : nr = 9 := BitVec.eq_of_toNat_eq h
    exact .keep (mmap_keep sink done)
  · obtain rfl : nr = 16 := BitVec.eq_of_toNat_eq h
    exact .keep (kept_row (by decide) (by decide) done)
  · obtain rfl : nr = 34 := BitVec.eq_of_toNat_eq h
    exact .keep (kept_row (by decide) (by decide) done)
  · obtain rfl : nr = 41 := BitVec.eq_of_toNat_eq h
    exact .keep (kept_row (by decide) (by decide) done)
  · obtain rfl : nr = 42 := BitVec.eq_of_toNat_eq h
    exact .keep (connect sink mi current done)
  · obtain rfl : nr = 57 := BitVec.eq_of_toNat_eq h
    exact .keep (kept_row (by decide) (by decide) done)
  · obtain rfl : nr = 61 := BitVec.eq_of_toNat_eq h
    exact .keep (kept_row (by decide) (by decide) done)
  · obtain rfl : nr = 62 := BitVec.eq_of_toNat_eq h
    exact .keep (kill sink mi current done)
  · obtain rfl : nr = 228 := BitVec.eq_of_toNat_eq h
    exact .keep (kept_row (by decide) (by decide) done)
  · obtain rfl : nr = 230 := BitVec.eq_of_toNat_eq h
    exact .keep (kept_row (by decide) (by decide) done)
  · obtain rfl : nr = 293 := BitVec.eq_of_toNat_eq h
    exact .keep (pipe2_keep sink done)
  · obtain rfl : nr = 318 := BitVec.eq_of_toNat_eq h
    exact .keep (kept_row (by decide) (by decide) done)

/-! ## The reply edge -/

theorem toInt_nonneg {n : Nat} (lt : n < 2^63) : 0 ≤ (BitVec.ofNat 64 n).toInt := by
  have e : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide))]
  have two : (2:Nat)^64 = 2 * 2^63 := by decide
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; omega), e]
  exact Int.natCast_nonneg n

theorem pipeAt_file {s : KernelState} {fd : Nat} (current : s.external.current = some pid1)
    (pipe : PipeAt s.external fd) : ∃ f id, descriptorFile? s pid1 fd = some f ∧ f.target = .pipe id := by
  obtain ⟨tid, task, table, entry, f, id, cur, found, tab, ent, file, target⟩ := pipe
  obtain rfl := Option.some.inj (cur.symm.trans current)
  refine ⟨f, id, ?_, target⟩
  unfold descriptorFile?
  simp only [Option.bind_eq_bind, found, Option.bind_some, tab, ent, file]

theorem reply_call_eq {s u : KernelState} {answers es} {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) :
    (Edge.mk s (.reply answers) u es).call = some ⟨pid1, (Engine.syscallNumber call.entry.context).toNat,
      Engine.syscallArguments call.entry.context, (Contracts.Attempt.callValue u pid1).map BitVec.toInt⟩ := by
  unfold Edge.call
  simp only [call.selected, pending, Option.bind_eq_bind, Option.bind_some]
  first
    | rfl
    | simp [Contracts.Attempt.callValue]

/-- A reply of PID 1 keeps the sink, or is an excluded call. -/
theorem reply_keep (rows : RowsKeep) {s u : KernelState} {answers es} (mi : MachineInv s) (sink : PipeId)
    (current : s.external.current = some pid1)
    (allowed : ∀ c, (Edge.mk s (.reply answers) u es).call = some c → c.nr ∈ pid1Numbers)
    (step : Engine.step P s (.reply answers) = .next u es) :
    KeepB sink s.external u.external ∨ Excluded ⟨s, .reply answers, u, es⟩ := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran done_ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    obtain rfl := Option.some.inj (call.selected.symm.trans current)
    have eq := reply_call_eq (u := u) (answers := answers) (es := es) pending
    have pipes : u.external.pipes = r.kernel.pipes := by
      have h := congrArg KernelData.pipes stored.fields
      exact h
    cases rows sink mi current (allowed _ eq) ran with
    | keep kept => exact .inl (kept.then_pipes pipes)
    | write one pipe =>
      obtain ⟨f, id, file, target⟩ := pipeAt_file current pipe
      exact .inr ⟨_, f, id, eq, file, target, .inl one⟩
    | read zero pipe cur count =>
      obtain ⟨f, id, file, target⟩ := pipeAt_file current pipe
      obtain ⟨n, lt, out⟩ := count
      obtain ⟨caller, rfl⟩ := Contracts.Attempt.complete_returns out (fun t hit => by
        have old : s.external.task? pid1 = some t := (cur pid1 current).symm.trans hit
        exact ⟨mi.pid1.pid1Quiet.not_pending old, (mi.pid1.settled t old).notify⟩) done_
      refine .inr ⟨_, f, id, eq, file, target, .inr ⟨zero, (BitVec.ofNat 64 n).toInt, ?_, toInt_nonneg lt⟩⟩
      show (Contracts.Attempt.callValue _ pid1).map BitVec.toInt = _
      rw [Contracts.Attempt.callValue_resumed]
      rfl
  | exit _ cur found phase =>
    obtain rfl := Option.some.inj (cur.symm.trans current)
    have good := (mi.pid1.settled _ found).phase
    rw [phase] at good
    exact good.elim
  | start cur found phase =>
    obtain rfl := Option.some.inj (cur.symm.trans current)
    have good := (mi.pid1.settled _ found).phase
    rw [phase] at good
    exact good.elim

/-! ## A PID-1 turn -/

/-- The caller of a PID-1 turn's call is PID 1. -/
theorem call_tid {e : Edge} {c : Call} (actor : e.actor = some pid1) (call : e.call = some c) :
    c.tid = pid1 := by
  obtain ⟨before, d, after, es⟩ := e
  cases d
  all_goals first
    | (obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl call
       exact Option.some.inj (ref.selected.symm.trans actor))
    | (obtain ⟨who, _⟩ := Contracts.Attempt.call_resume rfl call
       exact who.trans (Option.some.inj actor))
    | (simp [Edge.call] at call)

/-- A PID-1 turn keeps the sink, or is an excluded call. -/
theorem pid1_turn (rows : RowsKeep) (resume : ResumeKeep) {h : List Edge} {s u : KernelState} {d es}
    (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (sink : PipeId) (actor : (Edge.mk s d u es).actor = some pid1)
    (allowed : ∀ c, (Edge.mk s d u es).call = some c → c.nr ∈ pid1Numbers)
    (step : Engine.step P s d = .next u es) :
    KeepB sink s.external u.external ∨ Excluded ⟨s, d, u, es⟩ := by
  cases d
  all_goals first
    | exact reply_keep rows mi sink actor allowed step
    | exact .inl (KeepB.of_eq (SinkRun.run_pipes mi step))
    | exact .inl (KeepB.of_eq (SinkRun.schedule_pipes mi step))
    | (obtain rfl := Option.some.inj actor
       exact resume mi sink allowed step stop)
    | (simp [Edge.actor] at actor)

/-- A PID-1 turn keeps the sink's bytes once the sink is there after the turn. -/
theorem turn_keeps (rows : RowsKeep) (resume : ResumeKeep) {h s w d u es v i q tid sink}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (inv' : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (actor : (Edge.mk s d u es).actor = some pid1)
    (act : (monAt installed h).active = some i) (get : (monAt installed h).attempts[i]? = some q)
    (child : q.child = some tid) (_pipe : q.pipes[1]? = some sink) (outstanding : outstandingChild h = some tid)
    (present : (u.external.pipe? sink).isSome = true) :
    Llama2c.pipeBytes u sink = Llama2c.pipeBytes s sink := by
  have mi := src.machine
  have facts := inv'.edges _ (List.mem_append_right _ (List.mem_singleton_self _))
  have allowed : ∀ c, (Edge.mk s d u es).call = some c → c.nr ∈ pid1Numbers := by
    intro c call
    have who := call_tid actor call
    have p := facts.permitted c call
    simp only [permittedCall] at p
    obtain ⟨p1, -⟩ := p
    rw [if_pos who] at p1
    exact p1
  rcases pid1_turn rows resume mi src.extra.stop sink actor allowed step with kept | ⟨c, f, id, call, file, target, which⟩
  · exact kept.bytes_of_present present
  · have who := call_tid actor call
    rcases which with one | ⟨zero, n, res, pos⟩
    · exact (SinkMonitor.no_pipe_write inv'.endpoint.monitor act get child call who one file target).elim
    · exact (SinkMonitor.no_pipe_read inv.endpoint.monitor inv'.endpoint.monitor act get outstanding call
        who zero file target res pos).elim

/-- `ParentTurnKeepsSink` from the rows, the resume of PID 1 and the presence of the sink. -/
theorem parentTurnKeepsSink_of (rows : RowsKeep) (resume : ResumeKeep) (held : SinkReaderHeld) :
    Extra.EngineReplay.ParentTurnKeepsSink := by
  intro h s w d u es v i q tid sink inv src step inv' actor act get child pipe outstanding alive
  exact turn_keeps rows resume inv src step inv' actor act get child pipe outstanding
    (held inv src step inv' actor act get child pipe outstanding alive)

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply
