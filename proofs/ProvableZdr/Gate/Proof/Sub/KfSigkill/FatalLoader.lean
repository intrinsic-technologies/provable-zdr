import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipes
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWait
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalMonitor

/-! # B: the loader-death observation of a child with no pre-exec outcome

`loaderDeathFor_of_edge`: an emitted attempt whose child has no pre-exec outcome on the suffix
(`firstPreExecOutcome = none`), whose `execve` reply on the suffix reports a loader death, and
whose exit on the suffix is a SIGSEGV, satisfies `LoaderDeathFor`.

* Marker and output: PID 1 reads them after the reap (`MonReads`, `reads_monitor`), so on the
  suffix (`read_in_suffix`, the fork window has no completed wait4). Both pipes are empty there
  (`pipes_empty`, from `StatusFill`/`OutputFill`), so with `ReadEmpty` each read returns no byte:
  the marker is the EOF and the output is empty.
* The waited status reports SIGSEGV (`waited_segv`, from the published status at the reap).
* The exec names `/engine` and the loader death names inode 4 (`PreExecExecPath` at the loader
  edge, where the child is not yet exe 4 by `gate_at`).
* No `.run` edge of the attempt runs the child on exe 4: before the fork PID 1 is the only task
  (`ProcessDomain` with no outstanding child), after it `gate_at`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

set_option quotPrecheck false

/-- Copy of `Contracts/Attempt/History.lean` `inAttempt` (private there). -/
theorem in_attempt {tr : Trace} {q : Attempt} {K : Nat} {x : Edge}
    (lt : q.beginAt < K) (fin : ∀ f, q.finishAt = some f → K ≤ f)
    (hx : tr.edges[K]? = some x) : (attemptEdges tr q)[K - q.beginAt - 1]? = some x := by
  have lt' : K < tr.edges.length := (List.getElem?_eq_some_iff.mp hx).1
  rw [attemptEdges_getElem, ite_eq_left, show q.beginAt + 1 + (K - q.beginAt - 1) = K by omega]
  · exact hx
  · cases hf : q.finishAt with
    | none => simp; omega
    | some f => have := fin f hf; simp; omega

/-- A read of the attempt after one of its completed wait4 calls is on the suffix of the fork:
the fork window has no completed PID-1 wait4 before the fork (`attempt_fork_window`). -/
theorem read_in_suffix {h : List Edge} {idx : Nat} {q : Attempt} {tid : Tid} {prior : List Edge}
    {fork : Edge} {suffix : List Edge} {c : Call}
    (valid : (monAt installed h).valid = true)
    (quiet : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)))
    (index : (monAt installed h).attempts[idx]? = some q)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    (positive : 0 < tid.val) {j : Nat} {e : Edge} (lo : q.beginAt < j)
    (fin : ∀ f, q.finishAt = some f → j ≤ f) (atJ : h[j]? = some e)
    (reap : ReapBefore h q.beginAt j) : ∃ k : Nat, suffix[k]? = some e := by
  obtain ⟨_, _, noReap, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid quiet index split
    call who nr result positive
  obtain ⟨W, x, c', n, wlo, whi, atW, called, who', nr', res⟩ := reap
  have wp := in_attempt (tr := ⟨h, none⟩) wlo
    (fun f eq => Nat.le_trans (Nat.le_of_lt whi) (fin f eq)) atW
  have rp := in_attempt (tr := ⟨h, none⟩) lo fin atJ
  rw [split] at wp rp
  have afterFork : prior.length < W - q.beginAt - 1 := by
    by_cases early : W - q.beginAt - 1 < prior.length
    · rw [List.getElem?_append_left early] at wp
      exact (noReap x (List.mem_of_getElem? wp) c' n called who' nr' res).elim
    · apply Nat.lt_of_le_of_ne (by omega)
      intro same
      have eq : W - q.beginAt - 1 = prior.length := by omega
      rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at wp
      obtain rfl := Option.some.inj wp
      obtain rfl := Option.some.inj (call.symm.trans called)
      omega
  have offset : prior.length ≤ j - q.beginAt - 1 := by omega
  rw [List.getElem?_append_right offset] at rp
  obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show j - q.beginAt - 1 - prior.length ≠ 0 by omega)
  rw [eq] at rp
  exact ⟨k, rp⟩

/-- With no pre-exec outcome, PID 1's read of the status or the output pipe on the suffix
returns no byte. -/
theorem read_empty_at (readEmpty : ReadEmpty) (statusFill : StatusFill) (outputFill : OutputFill)
    {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (emitted : q.emittedReply.isSome = true)
    (child : q.child = some tid) (pipe : q.pipes[2]? = some status)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    (pending : firstPreExecOutcome tid status suffix = none)
    {k : Nat} {x : Edge} (at_ : suffix[k]? = some x) {id : PipeId}
    (which : id = status ∨ q.pipes[1]? = some id) {bytes : ByteArray}
    (read : MarkerRead x id bytes) : bytes.size = 0 := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have nonempty : 0 < suffix.length := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  have empty := pipes_empty statusFill outputFill inv src index emitted child pipe split call who nr
    result pending nonempty
  have before : Llama2c.pipeBytes x.before id = [] := by
    rcases which with rfl | out
    · exact empty.1 k x at_
    · exact empty.2 id out k x at_
  obtain ⟨base, rest, hist, _, _, _⟩ := site inv index split call who nr result (by omega)
  obtain ⟨⟨v, invX⟩, _, step⟩ := facts_at inv src (split_at hist at_)
  obtain ⟨c', file, call', who', nr', _, opened, target, ret⟩ := read
  have count := returned_count ret
  have le := readEmpty x c' file id _ invX step call' who' nr' opened target before count
  rw [Int.ofNat_eq_natCast] at le
  omega

/-- With no pre-exec outcome, the marker is the EOF. -/
theorem marker_eof (readEmpty : ReadEmpty) (statusFill : StatusFill) (outputFill : OutputFill)
    {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (emitted : q.emittedReply.isSome = true)
    (child : q.child = some tid) (pipe : q.pipes[2]? = some status)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    (pending : firstPreExecOutcome tid status suffix = none) : q.marker = some .empty := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  obtain ⟨⟨f, bytes⟩, em⟩ := Option.isSome_iff_exists.mp emitted
  obtain ⟨st, _, _, _, eof | ⟨byte, marker⟩⟩ := wait_and_marker index em child
  · exact eof
  · exfalso
    obtain ⟨j, e, lo', _, fin, atJ, reap, id, pipe2, read⟩ :=
      (reads_monitor installed ⟨h, none⟩ index).marker _ marker
    have valid : (monAt installed h).valid = true := inv.endpoint.monitor
    have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
      fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
    obtain ⟨k, atK⟩ := read_in_suffix valid hsq index split call who nr result (by omega) lo' fin atJ
      reap
    rw [pipe] at pipe2
    cases pipe2
    have zero := read_empty_at readEmpty statusFill outputFill inv src index emitted child pipe split
      call who nr result pending atK (.inl rfl) read
    simp [octets, ByteArray.size] at zero

/-- With no pre-exec outcome, the output is empty. -/
theorem output_empty (readEmpty : ReadEmpty) (statusFill : StatusFill) (outputFill : OutputFill)
    {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (emitted : q.emittedReply.isSome = true)
    (child : q.child = some tid) (pipe : q.pipes[2]? = some status)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    (pending : firstPreExecOutcome tid status suffix = none) : q.output.size = 0 := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  refine Classical.byContradiction fun size => ?_
  obtain ⟨j, e, bs, lo', _, fin, atJ, reap, ⟨id, pipe1, read⟩, nz⟩ :=
    (reads_monitor installed ⟨h, none⟩ index).output size
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨k, atK⟩ := read_in_suffix valid hsq index split call who nr result (by omega) lo' fin atJ
    reap
  exact nz (read_empty_at readEmpty statusFill outputFill inv src index emitted child pipe split
    call who nr result pending atK (.inr pipe1) read)

/-- A task running user code can be resumed. -/
theorem resumable_of_user {s : KernelState} {t : Tid} (ex : KernelData.UserExecution s.external t) :
    (Extra.taskResume? s t).isSome = true := by
  obtain ⟨task, found⟩ := Option.isSome_iff_exists.mp ex.present
  have eq : (s.external.task? t).get ex.present = task :=
    Option.some.inj ((Option.some_get ex.present).trans found)
  have user : task.phase.isUser = true := by
    have u := ex.user
    unfold KernelData.TaskAt.task at u
    rw [eq] at u
    exact u
  have sel := ex.selected
  cases hp : task.phase <;> simp [Task.Phase.isUser, hp] at user
  simp [Extra.taskResume?, found, hp, sel]

/-- The space of the current task. -/
theorem currentSpace_exec {s : KernelState} {t : Tid} (cur : s.external.current = some t) :
    s.external.currentSpace?.bind (·.executable) = childExecutable s t := by
  simp [KernelData.currentSpace?, KernelData.currentTask?, cur, childExecutable]

/-- No `.run` edge of the attempt runs the child on the engine executable. -/
theorem no_engine_run {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt}
    {tid : Tid} {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    (pending : firstPreExecOutcome tid status suffix = none) :
    ∀ e ∈ attemptEdges ⟨h, none⟩ q, ∀ inputs, e.decision = .run inputs →
      e.actor ≠ some tid ∨ e.before.external.currentSpace?.bind (·.executable) ≠ some 4 := by
  intro e mem inputs d
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨base, rest, hist, baseAt, _, _⟩ := site inv index split call who nr result (by omega)
  have actorEq : e.actor = e.before.external.current := by simp [Edge.actor, d]
  have mem' : e ∈ (prior ++ [fork]) ++ suffix := by rw [split] at mem; simpa using mem
  rcases List.mem_append.mp mem' with early | late
  · -- before the fork: PID 1 is the only task
    left
    obtain ⟨noFork, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq index split call
      who nr result (by omega)
    have start := Launch.attempt_begin_no_child installed ⟨h, none⟩ valid hsq index
      (by rw [split]; simp)
    rw [← baseAt] at start
    obtain ⟨A, B, hAB⟩ := List.append_of_mem early
    have lenEq := congrArg List.length hAB
    simp only [List.length_append, List.length_cons, List.length_nil] at lenEq
    have takeA : A = prior.take A.length := by
      have t := congrArg (List.take A.length) hAB
      rw [List.take_left, List.take_append_of_le_length (by omega)] at t
      exact t.symm
    have inPrior : ∀ y ∈ A, y ∈ prior := fun y m => by
      rw [takeA] at m
      exact List.mem_of_mem_take m
    have noneA : outstandingChild (base ++ A) = none :=
      ChildPremises.outstanding_none_before_fork base A start (fun y m => noFork y (inPrior y m))
    have hx : h = (base ++ A) ++ e :: (B ++ (suffix ++ rest)) := by
      rw [hist]
      calc (base ++ prior) ++ fork :: (suffix ++ rest)
          = base ++ ((prior ++ [fork]) ++ (suffix ++ rest)) := by simp
        _ = base ++ ((A ++ e :: B) ++ (suffix ++ rest)) := by rw [hAB]
        _ = (base ++ A) ++ e :: (B ++ (suffix ++ rest)) := by simp
    obtain ⟨⟨v, invX⟩, _, step⟩ := facts_at inv src hx
    have dom := invX.endpoint.refined.lifetime.domain
    rw [noneA] at dom
    rw [d] at step
    obtain ⟨t, task, cur, _⟩ := run_user step
    have one : t = pid1 :=
      (dom.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr task.present)).resolve_right (by simp)
    rw [actorEq, cur, one]
    intro same
    exact other (Option.some.inj same).symm
  · -- after the fork: the child is not yet exe 4 while it runs
    obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp late
    obtain ⟨⟨v, invX⟩, _, step⟩ := facts_at inv src (split_at hist atK)
    rw [d] at step
    obtain ⟨t, task, cur, _⟩ := run_user step
    by_cases same : t = tid
    · subst same
      right
      have gate := gate_at inv src index child split call who nr result atK
        (fun j y _ at' => no_exec pending y (List.mem_of_getElem? at')) (resumable_of_user task)
      rw [currentSpace_exec cur]
      exact gate
    · left
      rw [actorEq, cur]
      intro eq
      exact same (Option.some.inj eq)

/-- B. An emitted attempt whose child has no pre-exec outcome on the suffix, whose `execve` reply
on the suffix reports a loader death, and whose exit on the suffix is a SIGSEGV, satisfies
`LoaderDeathFor`. `published` is the published status at the reap (as in `waited_segv`). -/
theorem loaderDeathFor_of_edge (readEmpty : ReadEmpty) (path : PreExecExecPath)
    (statusFill : StatusFill) (outputFill : OutputFill)
    {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (emitted : q.emittedReply.isSome = true)
    (child : q.child = some tid) (pipe : q.pipes[2]? = some status)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    (pending : firstPreExecOutcome tid status suffix = none)
    (loader : ∃ ℓ ∈ suffix, ∃ answers, ∃ (pend : KernelData.PendingSyscall ℓ.before.external tid), ∃ file,
      ℓ.decision = .reply answers ∧ ℓ.before.external.pendingSyscall? tid = some pend ∧
      Engine.syscallNumber pend.entry.context = 59 ∧
      Event.execLoaderDeath tid.toProcessId file ∈ ℓ.events)
    (exit : ∃ x ∈ suffix, ∃ core, Event.exit tid.toProcessId (.killed Signal.SIGSEGV core) ∈ x.events)
    (published : ∀ x ∈ attemptEdges ⟨h, none⟩ q, Reaps tid x → ∀ p st,
      x.before.external.process? tid.toProcessId = some p → p.exitStatus = some st →
      ∃ core, st = .killed Signal.SIGSEGV core) :
    LoaderDeathFor ⟨h, none⟩ q := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  obtain ⟨⟨f, bytes⟩, em⟩ := Option.isSome_iff_exists.mp emitted
  obtain ⟨st, waited, release, drained, _⟩ := wait_and_marker index em child
  have eof := marker_eof readEmpty statusFill outputFill inv src index emitted child pipe split call
    who nr result pending
  have out := output_empty readEmpty statusFill outputFill inv src index emitted child pipe split
    call who nr result pending
  have segv := waited_segv inv src index child published waited
  have runs := no_engine_run inv src index child split call who nr result pending
  have inEdges : ∀ x ∈ suffix, x ∈ attemptEdges ⟨h, none⟩ q := fun x m => by rw [split]; simp [m]
  -- the loader edge
  obtain ⟨ℓ, memℓ, answers, pend, file, d, pendAt, num, death⟩ := loader
  obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp memℓ
  obtain ⟨base, rest, hist, _, _, _⟩ := site inv index split call who nr result (by omega)
  obtain ⟨⟨v, invL⟩, _, stepL⟩ := facts_at inv src (split_at hist atK)
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup pend
  have resumable : (Extra.taskResume? ℓ.before tid).isSome = true := by
    simp [Extra.taskResume?, found, phase]
  have notFour := gate_at inv src index child split call who nr result atK
    (fun j y _ at' => no_exec pending y (List.mem_of_getElem? at')) resumable
  rw [d] at stepL
  obtain ⟨engine, four⟩ := path pend invL other notFour num stepL
  have file4 := four _ _ death
  subst file4
  have callL : ∃ r, ℓ.call = some ⟨tid, (Engine.syscallNumber pend.entry.context).toNat,
      Engine.syscallArguments pend.entry.context, r⟩ := by
    simp [Edge.call, d, cur, pendAt]
  obtain ⟨r, callL⟩ := callL
  obtain ⟨x, memx, core, dies⟩ := exit
  show loaderDeathObserved _ _ = true
  unfold loaderDeathObserved
  simp only [Id.run, child, waited]
  rw [show ∀ b : Bool, (pure b : Id Bool) = b from fun _ => rfl]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨release, drained⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [ByteArray.isEmpty, out]
  · simp [eof]
  · simp [segv]
  · apply List.any_eq_true.mpr
    refine ⟨ℓ, inEdges ℓ memℓ, ?_⟩
    rw [callL]
    simp [num, engine]
  · apply List.any_eq_true.mpr
    refine ⟨ℓ, inEdges ℓ memℓ, List.any_eq_true.mpr ⟨_, death, by simp [loaderDeathEvent]⟩⟩
  · apply List.any_eq_true.mpr
    refine ⟨.killed Signal.SIGSEGV core, List.mem_flatMap.mpr ⟨x, inEdges x memx, ?_⟩, by simp⟩
    rw [← childExits_eq]
    exact List.mem_filterMap.mpr ⟨_, dies, by simp⟩
  · apply List.all_eq_true.mpr
    intro e mem
    split
    · rename_i inputs d'
      rcases runs e mem inputs d' with a | b
      · simp [a]
      · simp [b]
    · rfl

end ProvableZdr.Gate.Proof.KfSigkill
