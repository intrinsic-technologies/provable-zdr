import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerHistory
import ProvableZdr.Gate.Contracts.Reply.Complete

/-!
# The writer of the marker byte (`GateContract.marker_excludes_exec.writer`)

At an edge of the post-fork suffix where the marker byte first enters the status pipe, the
edge is the child's successful one-byte pre-exec write. Two facts give it:

* the kernel's pipe effects (`PipeGrowth`, a kernel fact): a byte enters a pipe's queue
  only through a completed `write`/`writev` on a description of that pipe, and a one-byte
  `write` that adds it returns 1;
* the monitor's validity, which attributes every pipe write: a write of the active attempt's
  child before its exec goes to `pipes[2]` with count 1, after its exec to `pipes[1]`; a PID-1
  write to a pipe goes to `pipes[0]` only (`observe`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A completed `write` is not an exec: `executed` needs a pending `execve` or an exec phase. -/
theorem write_not_executed {e : Edge} {c : Call} {tid : Tid} (call : e.call = some c)
    (nr : c.nr = 1) : executed e tid = false := by
  obtain ⟨s, d, u, es⟩ := e
  cases d with
  | reply answers =>
    obtain ⟨ref, pending, cnr, _, _⟩ := Contracts.Attempt.call_reply rfl call
    obtain ⟨current, found, phase⟩ := pendingSyscall_lookup ref
    dsimp only at current found pending
    unfold executed
    simp only [Id.run]
    by_cases same : tid = c.tid
    · subst same
      have nr' : Engine.syscallNumber ref.entry.context ≠ 59#64 := by
        intro bad; rw [bad, nr] at cnr; exact absurd cnr (by decide)
      simp [current, found, phase, pending]
      rw [if_neg nr']
      rfl
    · have : s.external.current ≠ some tid := by
        rw [current]; exact fun h => same (Option.some.inj h).symm
      simp [this]
      rfl
  | _ => simp [executed, Id.run]; rfl

/-- The monitor attributes a child's write through a pipe description to the active attempt's
child: before its exec the pipe is `pipes[2]` and the count is 1, after it `pipes[1]`. -/
theorem child_pipe_write {h : List Edge} {e : Edge} {c : Call} {f : OpenFile} {p : PipeId}
    {idx : Nat} {q : Attempt} (seen : e.call = some c) (child : c.tid ≠ pid1)
    (write : c.nr = 1 ∨ c.nr = 20)
    (channel : (channels (vsockOut installed.vsock (history (h ++ [e])))).valid = true)
    (valid : (monAt installed (h ++ [e])).valid = true)
    (active : (monAt installed h).active = some idx)
    (record : (monAt installed h).attempts[idx]? = some q)
    (file : e.callFile c = some f) (target : f.target = .pipe p) :
    q.child = some c.tid ∧ (childExecutable e.before c.tid = some 4 → q.pipes[1]? = some p) ∧
      (childExecutable e.before c.tid ≠ some 4 → q.pipes[2]? = some p ∧ c.args.arg3 = 1) := by
  have actor : e.actor ≠ some pid1 := by
    simpa only [Contracts.Reply.call_actor seen, ne_eq, Option.some.injEq] using child
  have quiet := MarkerHistory.child_channel_quiet channel actor
  have noReply : (installed.nsm.observe e).2 = [] := by
    cases dec : e.decision <;>
      simp [installed, nsmAPI, dec, seen, child, guard, bind, Option.bind, failure, Alternative.failure] <;>
      split <;> rfl
  have observed : (observe installed (monAt installed h) e).valid = true := by
    simpa only [monAt, monitor, history, List.foldl_append, List.foldl_cons, List.foldl_nil] using valid
  cases ns : installed.nsm.observe e with
  | mk reqs reps =>
    have r : reps = [] := by simpa [ns] using noReply
    subst reps
    cases reqs <;> rcases write with n | n <;>
      simp [observe, seen, n, child, quiet, ns, active, record, file, target, childExecutable,
        Id.run, bind, pure, forIn] at observed
    all_goals
      split at observed
      · rename_i owner
        simp only [Bool.and_eq_true] at observed
        obtain ⟨_, image⟩ := observed
        refine ⟨owner, fun eng => ?_, fun eng => ?_⟩
        · unfold childExecutable at eng
          rw [if_pos eng] at image
          exact (beq_iff_eq.mp image).symm
        · unfold childExecutable at eng
          rw [if_neg eng] at image
          simp only [Bool.and_eq_true, beq_iff_eq] at image
          exact ⟨image.1.symm, image.2⟩
      · simp at observed

/-- A loop whose body keeps its monitor or invalidates it ends at its start or invalid. -/
theorem forIn_keep_or_invalid {α : Type} (f : α → Monitor → Id (ForInStep Monitor))
    (body : ∀ op b, f op b = .yield b ∨ ∃ b', f op b = .yield b' ∧ b'.valid = false)
    (stays : ∀ op b, b.valid = false → ∃ b', f op b = .yield b' ∧ b'.valid = false) :
    ∀ (ops : List α) (b : Monitor), (forIn ops b f).valid = true → forIn (m := Id) ops b f = b := by
  have false_stays : ∀ (ops : List α) (b : Monitor), b.valid = false →
      (forIn (m := Id) ops b f).valid = false := by
    intro ops
    induction ops with
    | nil => intro b bad; exact bad
    | cons op ops ih =>
      intro b bad
      obtain ⟨b', step, bad'⟩ := stays op b bad
      simp only [List.forIn_cons, step]
      exact ih b' bad'
  intro ops
  induction ops with
  | nil => intro b _; rfl
  | cons op ops ih =>
    intro b ok
    rcases body op b with step | ⟨b', step, bad⟩
    · simp only [List.forIn_cons, step] at ok ⊢
      exact ih b ok
    · simp only [List.forIn_cons, step] at ok
      change (forIn (m := Id) ops b' f).valid = true at ok
      rw [false_stays ops b' bad] at ok
      cases ok

open Contracts.Reply in
/-- The stream loop leaves the monitor alone unless it invalidates it, for a call whose file is
not a socket: every stream fragment on such an edge is attributed to no socket. -/
theorem packets_nonsocket {m : Model} {a : Monitor} {e : Edge}
    (none : (e.call.bind (e.callFile ·)).bind m.vsock.socketId = none)
    (ok : (packets m a e).valid = true) : packets m a e = a := by
  unfold packets at ok ⊢
  simp only [Id.run, none, bind_pure] at ok ⊢
  apply forIn_keep_or_invalid _ _ _ _ _ ok
  · intro op b
    cases op with
    | stream id bs =>
      right
      refine ⟨{b with valid := false}, ?_, rfl⟩
      have hit : (b.terminalKill || Option.none != some id) = true := by simp
      simp only [hit, if_true]
      rfl
    | _ => left; rfl
  · intro op b _
    cases op with
    | stream id bs =>
      refine ⟨{b with valid := false}, ?_, rfl⟩
      have hit : (b.terminalKill || Option.none != some id) = true := by simp
      simp only [hit, if_true]
      rfl
    | _ => exact ⟨b, rfl, by assumption⟩

/-- The monitor accepts a PID-1 `write` through a pipe description only on the active attempt's
input pipe, before its start time. -/
theorem parent_pipe_write {h : List Edge} {e : Edge} {c : Call} {f : OpenFile} {p : PipeId}
    {idx : Nat} {q : Attempt} (seen : e.call = some c) (parent : c.tid = pid1) (nr : c.nr = 1)
    (valid : (monAt installed (h ++ [e])).valid = true)
    (active : (monAt installed h).active = some idx)
    (record : (monAt installed h).attempts[idx]? = some q)
    (file : e.callFile c = some f) (target : f.target = .pipe p) :
    q.pipes[0]? = some p ∧ q.t = none := by
  have none : (e.call.bind (e.callFile ·)).bind installed.vsock.socketId = none := by
    simp [seen, file, installed, vsockAPI, target]
  have pk := packets_nonsocket none (Contracts.Reply.valid_before_packets valid)
  unfold Contracts.Reply.packets at pk
  simp only [Id.run, bind_pure] at pk
  have observed : (observe installed (monAt installed h) e).valid = true := by
    simpa only [monAt, monitor, history, List.foldl_append, List.foldl_cons, List.foldl_nil] using valid
  unfold observe at observed
  simp only [Id.run] at observed
  erw [pk] at observed
  have noReply : (installed.nsm.observe e).2 = [] := by
    cases dec : e.decision <;>
      simp [installed, nsmAPI, dec, seen, nr, guard, bind, Option.bind, failure, Alternative.failure] <;>
      split <;> rfl
  have fileOf : (e.call.bind (e.callFile ·)) = some f := by simp [seen, file]
  cases ns : installed.nsm.observe e with
  | mk reqs reps =>
    have r : reps = [] := by simpa [ns] using noReply
    subst reps
    change (installed.nsm.observe e) = _ at ns
    cases reqs <;>
      simp [ns, seen, parent, nr, fileOf, file, target, active, record, Id.run, bind, pure, forIn] at observed
    all_goals
      by_cases bad : ¬q.pipes[0]? = some p ∨ q.t.isSome = true
      · rw [if_pos bad] at observed
        cases observed
      · simp only [not_or, Classical.not_not, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at bad
        exact bad

/-! ## The kernel fact and the reduction -/

/-- Attribution of a new byte, with a recorded return value for a pre-exec child's
one-byte write. This is the case used by the monitor after it identifies the writer. -/
def ChildPipeGrowth : Prop :=
  ∀ {h : List Edge} {w : Cursor} (e : Edge), Invariant installed h e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    ∀ (id : PipeId) (byte : UInt8), byte ∉ Llama2c.pipeBytes e.before id →
      byte ∈ Llama2c.pipeBytes e.after id →
      ∃ c f, e.call = some c ∧ (c.nr = 1 ∨ c.nr = 20) ∧ e.callFile c = some f ∧
        f.target = .pipe id ∧ (c.tid ≠ pid1 → childExecutable e.before c.tid ≠ some 4 →
          c.nr = 1 → c.args.arg3 = 1 → c.result = some 1)

/-- The child's successful one-byte status write is its recorded marker. -/
theorem marker_record {e : Edge} {c : Call} {f : OpenFile} {tid : Tid} {status : PipeId}
    (call : e.call = some c) (who : c.tid = tid) (nr : c.nr = 1) (size : c.args.arg3 = 1)
    (opened : e.callFile c = some f) (target : f.target = .pipe status) (one : c.result = some 1) :
    Contracts.Attempt.preExecObservation tid status e = some .markerWritten := by
  have quiet := write_not_executed (tid := tid) call nr
  have test : (OpenTarget.pipe status == OpenTarget.pipe status) = true := by
    change (status == status) = true
    exact beq_iff_eq.mpr rfl
  simp [Contracts.Attempt.preExecObservation, quiet, call, who, nr, size, opened, target, one,
    guard, test]

/-- Coordinates at every cut of the original attempt after its fork. -/
theorem take_after_fork {tr : Trace} {q : Attempt} {n : Nat} {base prior : List Edge} {f : Edge}
    {suffix : List Edge} (window : attemptEdges tr q = prior ++ f :: suffix)
    (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n)) {k : Nat}
    (bound : k ≤ suffix.length) :
    base.length = q.beginAt + 1 ∧
      tr.edges.take (q.beginAt + 1 + prior.length + 1 + k) = ((base ++ prior) ++ [f]) ++ suffix.take k := by
  have inside : q.beginAt + 1 < (tr.edges.take n).length := by
    apply Nat.lt_of_not_ge
    intro bad
    have none := List.drop_eq_nil_of_le bad
    rw [attemptEdges,← endAt,none] at window
    simp at window
  have size : base.length = q.beginAt+1 := by
    rw [baseAt,List.length_take,Nat.min_eq_left (Nat.le_of_lt inside)]
  refine ⟨size, ?_⟩
  let front := (base ++ prior) ++ [f]
  have len : front.length = q.beginAt + 1 + prior.length + 1 := by simp [front,size,Nat.add_assoc]
  have split : tr.edges = front ++ (suffix ++ tr.edges.drop n) := by
    simpa [front,List.append_assoc] using hist
  rw [← len,split,List.take_length_add_append,List.take_append_of_le_length bound]

/-- At the attempt's first post-fork cut the active entry is the tracked birth's, so the status
pipe is neither the input nor the output pipe. -/
theorem birth_pipes {tr : Trace} {q : Attempt} {idx n : Nat} {tid : Tid} {base prior : List Edge}
    {f : Edge} {suffix : List Edge} {c : Call} {status : PipeId}
    (track : Extra.ChildTrack Extra.ChildTrack.rules ((base ++ prior) ++ [f]) f.after)
    (empty : outstandingChild (base ++ prior) = none)
    (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (window : attemptEdges tr q = prior ++ f :: suffix)
    (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n))
    (call : f.call = some c) (who : c.tid = pid1) (fork : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (positive : 0 < tid.val)
    (recorded : q.pipes[2]? = some status) (nonempty : 0 < suffix.length) :
    q.pipes[0]? ≠ some status ∧ q.pipes[1]? ≠ some status := by
  obtain ⟨p, born⟩ := Extra.ChildTrack.birth_at_fork track empty call who fork result positive
  obtain ⟨_, _, _, _, ⟨q0, active, record, _, input, output, marker⟩, _, _, notInput, notOutput,
    _⟩ := born
  obtain ⟨_, _, _, _, activeAt, _, pipesAt⟩ :=
    Launch.attempt_fork_window installed tr valid quiet index window call who fork result positive
  have cut := (take_after_fork window endAt baseAt hist (k := 0) (Nat.zero_le _)).2
  simp only [Nat.add_zero, List.take_zero, List.append_nil] at cut
  have atIdx := (activeAt (prior.length+1) (by omega)).1
  rw [← Nat.add_assoc, cut, active] at atIdx
  cases Option.some.inj atIdx
  obtain ⟨after, lookup, pipes, _⟩ := pipesAt 0 (Nat.zero_le _)
  simp only [Nat.add_zero, cut] at lookup
  cases Option.some.inj (record.symm.trans lookup)
  rw [pipes, recorded] at marker
  cases Option.some.inj marker
  rw [pipes] at input output
  exact ⟨fun same => notInput (Option.some.inj (same.symm.trans input)),
    fun same => notOutput (Option.some.inj (same.symm.trans output))⟩

/-- The writer leaf reduced to the kernel's pipe effects: at the first appearance of the marker
byte in the status pipe, the edge is the child's successful one-byte pre-exec write. The monitor
rules out PID 1 (its pipe writes go to `pipes[0]`) and the child's engine writes (`pipes[1]`);
the tracked birth keeps both pipes apart from the status pipe `pipes[2]`. -/
theorem writer_of_child_growth (growth : ChildPipeGrowth) {tr : Trace} {idx : Nat} {q : Attempt} {tid : Tid}
    {byte : UInt8} {last : KernelState} {w : Cursor} {prior : List Edge} {fork : Edge}
    {suffix : List Edge} {c : Call} {status : PipeId} {n : Nat} {base : List Edge}
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (cut : attemptEdges tr q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (childPid : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (pipe : q.pipes[2]? = some status)
    (n_def : n = q.finishAt.getD tr.edges.length + 1)
    (base_def : base = List.take (q.beginAt + 1) (List.take n tr.edges))
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) last w)
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))
    (hvalid : (monAt installed tr.edges).valid = true)
    (hsq : ∀ (k : Nat), k < tr.edges.length →
      Launch.Send82Quiet (monAt installed (List.take k tr.edges)))
    (empty : outstandingChild (base ++ prior) = none) :
    ∀ (j : Nat) (ed : Edge), suffix[j]? = some ed →
      byte ∉ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix j) status →
      byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix (j + 1)) status →
      Contracts.Attempt.preExecObservation tid status ed = some .markerWritten := by
  intro j ed atJ notIn isIn
  have bound : j < suffix.length := (List.getElem?_eq_some_iff.mp atJ).1
  have atFork : base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges) =
      (base ++ prior) ++ fork :: (suffix ++ List.drop n tr.edges) := by simp
  have reachF : Reached installed ((base ++ prior) ++ fork :: (suffix ++ List.drop n tr.edges))
      last := atFork ▸ inv.reached
  obtain ⟨cutB, cutA⟩ := MarkerHistory.stateAt_read (CallSetup.last_segment reachF).2 atJ
  rw [cutB] at notIn
  rw [cutA] at isIn
  -- the edge's own position in the history
  have parts : suffix = suffix.take j ++ ed :: suffix.drop (j+1) := by
    conv => lhs; rw [← List.take_append_drop j suffix]
    rw [List.drop_eq_getElem_cons bound]
    have : suffix[j] = ed := by simpa [List.getElem?_eq_getElem bound] using atJ
    rw [this]
  let pre := (base ++ prior) ++ [fork] ++ suffix.take j
  have split : base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges) =
      pre ++ ed :: (suffix.drop (j+1) ++ List.drop n tr.edges) := by
    conv => lhs; rw [parts]
    simp [pre, List.append_assoc]
  have pos : (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))[pre.length]? = some ed := by
    rw [split]; simp
  obtain ⟨wsrc, invSrc⟩ := inv.prefix pre.length ed pos
  rw [split, List.take_left] at invSrc
  have reachE : Reached installed (pre ++ ed :: (suffix.drop (j+1) ++ List.drop n tr.edges)) last :=
    split ▸ inv.reached
  have step := (CallSetup.last_segment reachE).1
  obtain ⟨wdst, invDst⟩ := Contracts.Reply.after_edge inv split
  obtain ⟨c', f', seen, nr, file, target, one⟩ := growth ed invSrc step status byte notIn isIn
  -- the monitor's coordinates at `pre`
  obtain ⟨_, _, _, _, activeAt, _, pipesAt⟩ :=
    Launch.attempt_fork_window installed tr hvalid hsq index cut call who forkNr childPid (by omega)
  have cutJ := (take_after_fork cut n_def base_def hist (k := j) (Nat.le_of_lt bound)).2
  have act := (activeAt (prior.length + 1 + j) (by omega)).1
  rw [show q.beginAt + 1 + (prior.length + 1 + j) = q.beginAt + 1 + prior.length + 1 + j by omega,
    cutJ] at act
  obtain ⟨qk, record, pipes, owner⟩ := pipesAt j (Nat.le_of_lt bound)
  rw [cutJ] at record
  -- the tracked birth keeps the input and output pipes apart from the status pipe
  obtain ⟨wF, invF⟩ := Contracts.Reply.after_edge inv atFork
  obtain ⟨notIn0, notOut1⟩ := birth_pipes invF.sourceFacts.extra.childTrack empty hvalid hsq index
    cut n_def base_def hist call who forkNr childPid (by omega) pipe (by omega)
  have perm := (inv.edges ed (by rw [split]; simp)).permitted c' seen
  by_cases parent : c'.tid = pid1
  · have nr1 : c'.nr = 1 := by
      rcases nr with h1 | h20
      · exact h1
      · exfalso
        have allowed := perm.1
        simp [parent, h20] at allowed
    have input := parent_pipe_write seen parent nr1 invDst.endpoint.monitor act record file target
    rw [pipes] at input
    exact absurd input.1 notIn0
  · obtain ⟨own, eng, preExec⟩ := child_pipe_write seen parent nr invDst.endpoint.channels.channel
      invDst.endpoint.monitor act record file target
    rw [owner] at own
    have who' : c'.tid = tid := (Option.some.inj own).symm
    by_cases engine : childExecutable ed.before c'.tid = some 4
    · have output := eng engine
      rw [pipes] at output
      exact absurd output notOut1
    · obtain ⟨_, size⟩ := preExec engine
      have nr1 : c'.nr = 1 := by
        rcases nr with h1 | h20
        · exact h1
        · exfalso
          have allowed := perm.1
          unfold childExecutable at engine
          simp only [parent, if_false] at allowed
          rw [if_neg engine] at allowed
          simp [h20] at allowed
      exact marker_record seen who' nr1 size file target (one parent engine nr1 size)

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
