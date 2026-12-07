import ProvableZdr.Gate.Contracts.Launch.ChildOutcomeAssembly
import ProvableZdr.Gate.Contracts.Launch.MarkerReadPositive
import ProvableZdr.Gate.Contracts.Launch.KilledOrLoaderSplit
import ProvableZdr.Gate.Contracts.Launch.WaitCallRegisters
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WaitWindow
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-!
# `GateContract.childOutcome`, reduced to routed facts

The leaf splits each emitting attempt at the fork of its child (`ChildPremises.fork_outcome_split`)
and builds `ChildPremises.Assembly.ForkFacts` there (`forkFacts_of`); the assembly
(`childOutcome_of_fork_facts`, fixed for the newer `wait_site_of_rseq`) does the rest. Supplied:

* `fresh`, `uniqueKill`, `beforeFork`, `waitRegisters`: from the monitor and the measured rows;
* `waitCall` (`WaitArgs`): `KernelStop.blocked` (the child arm of `ParentWaitArgs`) and the
  measured wait4 wrappers (`wait4_saved_arguments`);
* `beforeFork`'s `WaitCompletes`: `KernelStop.issue` and the saved entry;
* `lifetime`: the outstanding child (`window_outstanding`: `attempt_fork_window`, and the first reap
  is exact, `first_reap_exact`), the process domain, and `ChildPresentNoFailedWait` (matching
  `Sub.MTruncate.ChildPresentNoFailedWait`) with its no-failed-wait premise (`no_failed_wait`);
* `markerRead` (`MarkerReads`): the monitor's reap before the status read (`EarlierReap`),
  `window_outstanding`, and `ExecPipes.marker_read_positive`.

`childOutcome_of_routed` names what is left: kernel facts (`Pid1NoStaleWait`, `Pid1WaitRelease`,
`ChildPresentNoFailedWait`, `PipeDrain`), handler facts (`WriteFills`, `ReadPositive`), code
facts on the status pipe (`StatusReaders`, `StatusHeld`; with `PipeDrain` they give
`StatusFrame`) and the child's exits (`NoVoluntaryExits`, `FatalOnlyKills`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser
open Contracts.Attempt

/-- A property of every selected fork of an emitting attempt at a reached state: the context in
which the `ForkFacts` fields are stated. -/
def AtFork (P : List Edge → Attempt → Tid → PipeId → List Edge → Edge → List Edge → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call},
    Invariant installed h s w → (monAt installed h).attempts[idx]? = some q →
    q.emittedReply.isSome = true → q.child = some tid → q.pipes[2]? = some status →
    attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix → fork.call = some c → c.tid = pid1 →
    c.nr = 57 → c.result = some (Int.ofNat tid.val) → P h q tid status prior fork suffix

/-- The three windows of the suffix on which `ForkFacts` restricts the child's exits: the whole
suffix when the child reaches no pre-exec outcome, the edges up to and including its first
outcome, and the edges after a blocked reporter. -/
def OutcomeWindows (W : List Edge → Prop) (tid : Tid) (status : PipeId) (suffix : List Edge) :
    Prop :=
  (firstPreExecOutcome tid status suffix = none → W suffix) ∧
  (∀ earlier edge later o, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, preExecObservation tid status x = none) →
    preExecObservation tid status edge = some o → W (earlier ++ [edge])) ∧
  (∀ earlier edge later, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, preExecObservation tid status x = none) →
    preExecObservation tid status edge = some .reporterBlocked → W later)

/-! ## Residuals -/

/-- **Kernel fact** (`Contracts.Reply.Pid1WaitCompletes` on every reached history): a PID-1
wait4 that blocks completes, as a PID-1 wait4 edge with a result, before PID 1 completes any
other call. -/
def WaitCompletes : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
    Contracts.Reply.Pid1WaitCompletes h

/-- **Residual** (`ForkFacts.lifetime`): the child is in the process table after each edge from
the fork until PID 1's wait4 reaps it, and not after the reap. -/
def Lifetime : Prop :=
  AtFork fun _ _ tid _ _ fork suffix =>
    ∀ (j : Nat) (x : Edge), (fork :: suffix)[j]? = some x →
      ((x.after.external.process? tid.toProcessId).isSome = true ↔
        ∀ (i : Nat) (y : Edge), i ≤ j → (fork :: suffix)[i]? = some y → ¬Reaps tid y)

/-- **Residual** (the wait4 call site; `WaitSite` beyond the measured row): a PID-1 wait4 after
the fork passes a status pointer, and when PID 1 is blocked at its source, the saved wait is this
call's child wait. -/
def WaitArgs : Prop :=
  AtFork fun _ _ _ _ _ _ suffix =>
    ∀ e ∈ suffix, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 61 →
      c.args.arg2 ≠ 0 ∧ ∀ t, e.before.external.task? pid1 = some t → ∀ entry reason,
        t.phase = .blocked entry reason →
          reason = .child (.pid ⟨(c.args.arg1.setWidth 32).toNat⟩) c.args.arg2 c.args.arg4

/-- **Residual** (child code path): the child publishes no voluntary exit status on the three
windows; it reaches `exit_group` only after its marker write returns. -/
def NoVoluntaryExits : Prop :=
  AtFork fun _ _ tid status _ _ suffix => OutcomeWindows (NoVoluntaryExit tid) tid status suffix

/-- **Residual** (child code path and signal sources): a fatal signal of the child on the three
windows is SIGKILL, or the loader death the statement names. -/
def FatalOnlyKills : Prop :=
  AtFork fun h q tid status _ _ suffix =>
    OutcomeWindows (FatalOnlyKill ⟨h, none⟩ q tid) tid status suffix

/-- **Residual** (`ForkFacts.markerRead`): after the child's successful one-byte status write as
its first pre-exec outcome, the recorded marker is the bytes of a read that returned some. -/
def MarkerReads : Prop :=
  AtFork fun _ q tid status _ _ suffix =>
    ∀ earlier edge later, suffix = earlier ++ edge :: later →
      (∀ x ∈ earlier, preExecObservation tid status x = none) →
      ∀ c file, edge.call = some c → c.tid = tid → c.nr = 1 → c.args.arg3 = 1 →
      edge.callFile c = some file → file.target = .pipe status → c.result = some 1 →
      ∀ bytes, q.marker = some bytes → ∃ (read : Edge) (call : Call) (addr : BitVec 64) (n : Int),
        call.result = some n ∧ 0 < n ∧ returnedBytes read call addr = some bytes

/-! ## Routed facts

Each needs a new kernel-model invariant or handler proof; no carried field supplies it. -/

/-- **Routed (kernel invariant).** PID 1 is never blocked on a stale exact-PID wait.
`KernelData.reapProcess` turns PID 1's `.child (.pid c)` wait into `.stalePid` only when `c` is
reaped by someone else: by an auto-reap under `SIG_IGN`/`SA_NOCLDWAIT` (PID 1's dispositions are
empty at boot and PID 1 never calls `rt_sigaction`), or by `reapExternal` (PID 1's child keeps
`parentThread = some pid1`). `GateWaits` and `KernelStop.waitArgs` both admit `.stalePid`. -/
def Pid1NoStaleWait : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
    ∀ (t : Task) (entry : SyscallEntry) (addr usage : BitVec 64), s.external.task? pid1 = some t →
      t.phase ≠ .blocked entry (.child .stalePid addr usage)

/-- **Routed (kernel step).** PID 1 gives up a saved wait4 entry only on the edge that observes
its wait4 call with a result. `KernelStop.issue` already rules out a switch to another entry;
`Coverage.CtxFrame` lets any decision park a blocked call. -/
def Pid1WaitRelease : Prop :=
  ∀ {h : List Edge} {w : Cursor} (e : Edge), Invariant installed h e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    ∀ (t : Task) (entry : SyscallEntry), e.before.external.task? pid1 = some t →
      Extra.KernelStop.entryOf t.phase = some entry → Engine.syscallNumber entry.context = 61 →
      ∀ t' : Task, e.after.external.task? pid1 = some t' → Extra.KernelStop.entryOf t'.phase = none →
        ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.result.isSome = true

/-! Local copy of `Sub.MTruncate.ChildPresentNoFailedWait`
(`Sub/MTruncate/ChildPresentDefs.lean`), verbatim apart from the namespace. -/

/-- **Kernel invariant.** While no PID-1 `wait4` in `h` has
returned a negative value, the outstanding child's process is in the table. (Without the last
premise it is false: PID 1's `wait4` reaps before `writeUser32 &st`, which may fail.) `Src` is the
record the routed slot rows read at a source, required at the state and at every earlier source. -/
def ChildPresentNoFailedWait (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Src h s →
    (∀ {pre : List Edge} {x : Edge} {tail : List Edge}, h = pre ++ x :: tail → Src pre x.before) →
    ∀ tid : Tid, outstandingChild h = some tid →
    (∀ x ∈ h, ∀ (c : Call) (n : Int), x.call = some c → c.tid = pid1 → c.nr = 61 →
      c.result = some n → 0 ≤ n) →
    (s.external.process? tid.toProcessId).isSome = true

/-! ## Supplied fields -/

/-- `Send82Quiet` keeps every later attempt from beginning before this attempt's recorded end:
inside the attempt's window the active attempt is this one, and the active attempt is the last. -/
theorem noEarlierNext_of_quiet {h : List Edge} {idx : Nat} {q : Attempt}
    (valid : (monAt installed h).valid = true)
    (hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)))
    (record : (monAt installed h).attempts[idx]? = some q) :
    Contracts.Reply.NoEarlierNext h idx q := by
  obtain ⟨_, _, _, window⟩ := Launch.attempt_birth_and_active installed h valid hsq record
  intro j q' lj hq'
  obtain ⟨blt, _, big⟩ := Contracts.Reply.created hq'
  apply Nat.le_of_not_lt
  intro early
  by_cases order : q.beginAt ≤ q'.beginAt
  · have act := (window (q'.beginAt + 1) (by omega) (by omega) (fun f hf => by
      simp only [hf, Option.getD_some] at early; omega)).1
    have last : idx + 1 = (Contracts.Reply.monK h (q'.beginAt + 1)).attempts.size :=
      Contracts.Reply.last_all h (q'.beginAt + 1) idx act
    omega
  · obtain ⟨_, small0, _⟩ := Contracts.Reply.created record
    have grow := (Contracts.Reply.steps_mono h (show q'.beginAt + 1 ≤ q.beginAt by omega)).1
    omega

/-- `ForkFacts.fresh`: no process has the child's id at the source of the fork. -/
theorem fork_fresh {h s w} {idx : Nat} {q : Attempt} {tid : Tid} {prior : List Edge} {fork : Edge}
    {suffix : List Edge} {c : Call} (inv : Invariant installed h s w)
    (record : (monAt installed h).attempts[idx]? = some q)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val) :
    fork.before.external.process? tid.toProcessId = none := by
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨noFork, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq record split call who
    nr result (by omega)
  have start := Launch.attempt_begin_no_child installed ⟨h, none⟩ valid hsq record
    (by rw [split]; simp)
  have hist : h = (h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1) ++ prior ++
      fork :: (suffix ++ h.drop (q.finishAt.getD h.length + 1)) := by
    calc h = ((h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1) ++
          attemptEdges ⟨h, none⟩ q) ++ h.drop (q.finishAt.getD h.length + 1) := by
            simp [attemptEdges]
      _ = _ := by simp [split, List.append_assoc]
  generalize (h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1) = base at hist start
  have pos : h[(base ++ prior).length]? = some fork := by
    rw [hist, List.append_assoc, ← List.append_assoc base prior]
    simp
  obtain ⟨v, forkInv⟩ := inv.prefix (base ++ prior).length fork pos
  have cut : h.take (base ++ prior).length = base ++ prior := by
    conv => lhs; rw [hist]
    rw [List.append_assoc, ← List.append_assoc base prior]
    exact List.take_left
  rw [cut] at forkInv
  have empty := ChildPremises.outstanding_none_before_fork base prior start noFork
  exact ChildPremises.absent_of_no_outstanding forkInv empty lo

/-- `ForkFacts.waitRegisters`: the measured wait4 row has no rusage buffer, and PID 1's settled
task has no rseq area and no refresh. -/
theorem fork_waitRegisters {h s w} {q : Attempt} {prior : List Edge} {fork : Edge}
    {suffix : List Edge} (inv : Invariant installed h s w)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) :
    ∀ e ∈ suffix, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 61 →
      c.args.arg4 = 0 ∧ ∀ t, e.before.external.task? pid1 = some t → t.rseq = none ∧ t.rseqNotify = false := by
  intro e mem c seen parent wait
  have inside : e ∈ attemptEdges ⟨h, none⟩ q := by rw [split]; simp [mem]
  have archived : e ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop inside)
  obtain ⟨k, at_k⟩ := List.mem_iff_getElem?.mp archived
  obtain ⟨v, src⟩ := inv.prefix k e at_k
  have mi := src.sourceFacts.machine
  exact fork_facts_waitRegisters mi.pid1Ctx seen parent wait (fun _ _ row => (row.wait rfl).2)
    (fun t found => ⟨(mi.pid1.settled t found).rseq, (mi.pid1.settled t found).notify⟩)

/-! ## `WaitArgs` -/

section Wait4Status
open LinuxUser.Machine LinuxUserProofs Contracts.Reply CallSetup Census Census.Prov

/-- The proof of `Extra.KernelStop.wait4_status_range_at_issue`, with conclusion `≠ 0`: each of
the four wait wrappers passes the address of a stack local. -/
theorem wait4_status_nonzero_at_issue {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (archive : FrameArchive h)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (on : Control.selected s) (pc : s.RIP = 0x400270) :
    (Engine.syscallArguments (ThreadContext.capture s)).arg2 ≠ 0 := by
  obtain ⟨f,top,call,addr⟩ := Pid1Prov.waitStatus_of_table inv past machines on pc
  have sites : ∀ p ∈ gateDirectSources 0x400260,
      p = 0x400446 ∨ p = 0x400643 ∨ p ∈ [0x403895,0x4039c2] := by decide +kernel
  rcases sites _ call with helper | cleanup | direct
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,sp⟩ := requestCallerFrames inv past archive top
      (by rw [helper]; decide) (by rw [helper]; decide) (by rw [helper]; decide +kernel)
    rw [addr,sp,helper]; decide
  · obtain ⟨_,_,_,_,sp⟩ := cleanupCallerFrames inv past archive top
      (by rw [cleanup]; decide) (by rw [cleanup]; decide) (by rw [cleanup]; decide +kernel)
    rw [addr,sp,cleanup]; decide
  · obtain ⟨_,_,prior,_,_,sel⟩ := callerArchive inv past machines (List.mem_of_head? top)
    have bounds : ∀ ip ∈ [0x403895,0x4039c2], 0x4011b1 ≤ ip ∧ ip ≤ 0x4057e4 ∧
        Pid1Prov.waitOffset ip = 0x1e0 := by decide +kernel
    obtain ⟨lo,hi,off⟩ := bounds _ direct
    have sp := prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl ⟨lo,hi⟩)
    have stack : f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP := BitVec.toNat_inj.mp sp
    rw [addr,stack,off]; decide

end Wait4Status

/-- A PID-1 wait4 on an archived edge passes a status pointer: the measured invocation does, and
`wait4_saved_arguments` carries it to the saved entry the call is read from. -/
theorem wait_status_nonzero {h s w} {e : Edge} {c : Call} (inv : Invariant installed h s w)
    (mem : e ∈ h) (seen : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 61) :
    c.args.arg2 ≠ 0 := by
  obtain ⟨k, at_k⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨v, src⟩ := inv.prefix k e at_k
  have facts := src.sourceFacts
  obtain ⟨task, entry, found, phase, number, args⟩ := pid1_call_entry seen who
  have num : Engine.syscallNumber entry.context = 61 :=
    BitVec.eq_of_toNat_eq (by rw [← number, nr]; rfl)
  rw [args]
  exact Extra.KernelStop.wait4_saved_arguments src facts.machine (Pid1Prov.sourceFrameArchive facts)
    facts.extra.transfers ⟨task, found, phase⟩ num (fun raw => raw.arg2 ≠ 0)
    (fun prior past archive machines on pc _ =>
      wait4_status_nonzero_at_issue prior past archive machines on pc)

/-- When PID 1 is blocked at the source of its wait4 edge, the saved wait is the child wait of
the call: `KernelStop.blocked` (`waitArgs` and the child arm of `ParentWaitArgs`) fixes the
pointers and the PID; `Pid1NoStaleWait` rules out the stale target. -/
theorem wait_blocked_child (noStale : Pid1NoStaleWait) {h s w} {e : Edge} {c : Call}
    (inv : Invariant installed h s w) (mem : e ∈ h) (seen : e.call = some c) (who : c.tid = pid1)
    (nr : c.nr = 61) :
    ∀ t, e.before.external.task? pid1 = some t → ∀ entry reason, t.phase = .blocked entry reason →
      reason = .child (.pid ⟨(c.args.arg1.setWidth 32).toNat⟩) c.args.arg2 c.args.arg4 := by
  intro t found entry reason blocked
  obtain ⟨k, at_k⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨v, src⟩ := inv.prefix k e at_k
  obtain ⟨task, entry', found', phase', number, args⟩ := pid1_call_entry seen who
  have same := Option.some.inj (found.symm.trans found')
  subst same
  rcases phase' with pending | ⟨wait', blocked'⟩
  · rw [blocked] at pending; cases pending
  · rw [blocked] at blocked'
    cases blocked'
    have num : Engine.syscallNumber entry.context = 61 :=
      BitVec.eq_of_toNat_eq (by rw [← number, nr]; rfl)
    obtain ⟨wa, _, _, parent⟩ :=
      src.sourceFacts.extra.stop.blocked pid1 t entry reason found blocked (.inl rfl)
    obtain ⟨target, addr, usage, rfl⟩ := (parent rfl).wait4 num
    simp only [Extra.KernelStop.waitArgs] at wa
    obtain ⟨_, _, status, use, _, _, child, _, _, sel, tgt⟩ := wa
    rcases tgt with rfl | rfl
    · rw [args, status, use, sel]
    · exact (noStale src t entry addr usage found blocked).elim

/-- `WaitArgs` from `KernelStop`, the measured wait4 wrappers and `Pid1NoStaleWait`. -/
theorem waitArgs_of (noStale : Pid1NoStaleWait) : WaitArgs := by
  intro h s w idx q tid status prior fork suffix c inv record emits child pipe split call who nr result
  intro e member d seen parent waitNr
  have inside : e ∈ attemptEdges ⟨h, none⟩ q := by rw [split]; simp [member]
  have archived : e ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop inside)
  exact ⟨wait_status_nonzero inv archived seen parent waitNr,
    wait_blocked_child noStale inv archived seen parent waitNr⟩

/-! ## `WaitCompletes` -/

/-- An archived edge: the history splits at it, it is an accepted step, its source and target
carry the invariant, and the next edge starts at its target. -/
theorem edge_facts {h s w} {n : Nat} {z : Edge} (inv : Invariant installed h s w)
    (at_n : h[n]? = some z) :
    h = h.take n ++ z :: h.drop (n + 1) ∧
    Engine.step P z.before z.decision = .next z.after z.events ∧
    (∃ v, Invariant installed (h.take n) z.before v) ∧
    (∃ v, Invariant installed (h.take n ++ [z]) z.after v) ∧
    (∀ z', h[n + 1]? = some z' → z'.before = z.after) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_n
  have split : h = h.take n ++ z :: h.drop (n + 1) := by
    conv => lhs; rw [← List.take_append_drop n h]
    rw [List.drop_eq_getElem_cons lt, eq]
  have reach : Reached installed (h.take n ++ z :: h.drop (n + 1)) s := split ▸ inv.reached
  obtain ⟨step, path⟩ := CallSetup.last_segment reach
  refine ⟨split, step, inv.prefix n z at_n, Contracts.Reply.after_edge inv split, ?_⟩
  intro z' next
  obtain ⟨lt', eq'⟩ := List.getElem?_eq_some_iff.mp next
  rw [List.drop_eq_getElem_cons lt', eq'] at path
  obtain ⟨b, d, a, es⟩ := z'
  cases path
  rfl

/-- One edge with PID 1 holding a wait4 entry at its source: it completes the call, or PID 1
holds the same entry at its target. `KernelStop.issue` at the target excludes another entry
(an entry issued on this edge needs PID 1 in user mode at its source). -/
theorem wait_entry_step (release : Pid1WaitRelease) {h s w} {n : Nat} {z : Edge}
    {entry : SyscallEntry} (inv : Invariant installed h s w) (at_n : h[n]? = some z)
    (number : Engine.syscallNumber entry.context = 61)
    (held : ∃ t, z.before.external.task? pid1 = some t ∧ Extra.KernelStop.entryOf t.phase = some entry) :
    (∃ c, z.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.result.isSome = true) ∨
      ∃ t, z.after.external.task? pid1 = some t ∧ Extra.KernelStop.entryOf t.phase = some entry := by
  obtain ⟨t, found, entryEq⟩ := held
  obtain ⟨_, step, ⟨v, src⟩, ⟨v', dst⟩, _⟩ := edge_facts inv at_n
  obtain ⟨t', found', _⟩ := dst.sourceFacts.machine.pid1.pid1Process.task
  cases now : Extra.KernelStop.entryOf t'.phase with
  | none => exact .inl (release z src step t entry found entryEq number t' found' now)
  | some other =>
    right
    refine ⟨t', found', ?_⟩
    obtain ⟨pre, x, tail, i, owner, mid, cut, run, _, _, kept⟩ :=
      dst.sourceFacts.extra.stop.issue pid1 t' other found' now
    rcases List.eq_nil_or_concat tail with rfl | ⟨tail', y, rfl⟩
    · obtain ⟨_, last⟩ := List.append_inj' cut rfl
      cases last
      have user := owner.user
      have get : owner.toTaskAt.task = t := Option.some.inj ((Option.some_get _).trans found)
      rw [get] at user
      cases ph : t.phase <;> simp [ph, Extra.KernelStop.entryOf] at entryEq <;>
        simp [ph, Task.Phase.isUser] at user
    · have eq : h.take n ++ [z] = (pre ++ x :: tail') ++ [y] := by rw [cut]; simp
      obtain ⟨_, last⟩ := List.append_inj' eq rfl
      cases last
      obtain ⟨t'', hit, same⟩ := kept z (by simp) z.before.external (by simp)
      have tt := Option.some.inj (found.symm.trans hit)
      subst tt
      rw [now]
      exact same.symm.trans entryEq

/-- `WaitCompletes` from `KernelStop` and `Pid1WaitRelease`: PID 1 holds the blocked call's
entry from the wait4 edge on until an edge completes it; the later call with a result is that
completion or comes from the same entry. -/
theorem waitCompletes_of (release : Pid1WaitRelease) : WaitCompletes := by
  intro h s w inv K F x y c d lt atK atF seenX seenY whoC whoD nrC noneC someD
  obtain ⟨tx, entry, foundX, phaseX, numberX, _⟩ := pid1_call_entry seenX whoC
  have num : Engine.syscallNumber entry.context = 61 :=
    BitVec.eq_of_toNat_eq (by rw [← numberX, nrC]; rfl)
  have heldX : Extra.KernelStop.entryOf tx.phase = some entry := by
    rcases phaseX with p | ⟨_, p⟩ <;> rw [p] <;> rfl
  have lenF := (List.getElem?_eq_some_iff.mp atF).1
  have walk : ∀ m, K + m < F → ∀ z, h[K + m]? = some z →
      (∃ K' z' c', K < K' ∧ K' ≤ K + m ∧ h[K']? = some z' ∧ z'.call = some c' ∧ c'.tid = pid1 ∧
        c'.nr = 61 ∧ c'.result.isSome = true) ∨
      ∃ t, z.after.external.task? pid1 = some t ∧ Extra.KernelStop.entryOf t.phase = some entry := by
    intro m
    induction m with
    | zero =>
      intro _ z atZ
      rw [Nat.add_zero, atK] at atZ
      cases atZ
      rcases wait_entry_step release inv atK num ⟨tx, foundX, heldX⟩ with
        ⟨c', seen', _, _, isSome⟩ | kept
      · rw [seenX] at seen'
        cases seen'
        rw [noneC] at isSome
        cases isSome
      · exact .inr kept
    | succ m ih =>
      intro bound z atZ
      have lenZ := (List.getElem?_eq_some_iff.mp atZ).1
      obtain ⟨prev, prevAt⟩ : ∃ z, h[K + m]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rcases ih (by omega) prev prevAt with ⟨K', z', c', lo, hi, rest⟩ | ⟨t, found, held⟩
      · exact .inl ⟨K', z', c', lo, by omega, rest⟩
      · have adj : z.before = prev.after :=
          (edge_facts inv prevAt).2.2.2.2 z (by simpa only [Nat.add_assoc] using atZ)
        rcases wait_entry_step release inv atZ num ⟨t, adj ▸ found, held⟩ with
          ⟨c', seen', who', nr', some'⟩ | kept
        · exact .inl ⟨K + (m + 1), z, c', by omega, Nat.le_refl _, atZ, seen', who', nr', some'⟩
        · exact .inr kept
  obtain ⟨prev, prevAt⟩ : ∃ z, h[K + (F - 1 - K)]? = some z :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rcases walk (F - 1 - K) (by omega) prev prevAt with ⟨K', z', c', lo, hi, rest⟩ | ⟨t, found, held⟩
  · exact ⟨K', z', c', lo, by omega, rest⟩
  · have adj : y.before = prev.after :=
      (edge_facts inv prevAt).2.2.2.2 y (by rwa [show K + (F - 1 - K) + 1 = F by omega])
    obtain ⟨ty, entry', foundY, phaseY, numberY, _⟩ := pid1_call_entry seenY whoD
    rw [adj] at foundY
    have tt := Option.some.inj (found.symm.trans foundY)
    subst tt
    have same : entry' = entry := by
      rcases phaseY with p | ⟨_, p⟩ <;> rw [p] at held <;> exact Option.some.inj held
    subst same
    refine ⟨F, y, d, lt, Nat.le_refl _, atF, seenY, whoD, ?_, someD⟩
    rw [numberY, num]
    rfl

/-! ## `Lifetime` -/

/-- With no PID-1 fork result on the edge and no reap of `tid`, the outstanding child stays. -/
theorem childAfter_keep {tid : Tid} {y : Edge}
    (noFork : ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (noReap : ¬Reaps tid y) : childAfter (some tid) y = some tid := by
  unfold childAfter
  split
  · rename_i c seen
    split
    · rfl
    · rename_i who
      have who := Classical.not_not.mp who
      split
      · rename_i n nr res
        exact (noFork c n seen who nr res).elim
      · rename_i n nr res
        dsimp only
        split
        · rename_i cond
          exact (noReap ⟨c, seen, who, nr, by rw [res, cond.1]⟩).elim
        · rfl
      · rfl
  · rfl

/-- With no PID-1 fork result on the edge, no child stays no child. -/
theorem childAfter_none {y : Edge}
    (noFork : ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) :
    childAfter none y = none := by
  unfold childAfter
  split
  · rename_i c seen
    split
    · rfl
    · rename_i who
      have who := Classical.not_not.mp who
      split
      · rename_i n nr res
        exact (noFork c n seen who nr res).elim
      · rfl
      · rfl
  · rfl

/-- A reap that passes `tid` exactly clears it as the outstanding child. -/
theorem childAfter_reap {tid : Tid} {y : Edge} {c : Call} (seen : y.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 61) (res : c.result = some (Int.ofNat tid.val))
    (a1 : c.args.arg1 = BitVec.ofNat 64 tid.val) (a3 : c.args.arg3 = 0) :
    childAfter (some tid) y = none := by
  unfold childAfter
  rw [seen]
  simp [who, nr, res, a1, a3]

/-- The edges from the fork, at their attempt and trace positions. -/
theorem suffix_at {h : List Edge} {q : Attempt} {prior suffix : List Edge} {fork : Edge}
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) :
    (∀ i y, (fork :: suffix)[i]? = some y →
      (attemptEdges ⟨h, none⟩ q)[prior.length + i]? = some y ∧
        h[q.beginAt + 1 + (prior.length + i)]? = some y) ∧
    (∀ i y, i < (fork :: suffix).length → h[q.beginAt + 1 + (prior.length + i)]? = some y →
      (fork :: suffix)[i]? = some y) := by
  have first : ∀ i y, (fork :: suffix)[i]? = some y →
      (attemptEdges ⟨h, none⟩ q)[prior.length + i]? = some y ∧
        h[q.beginAt + 1 + (prior.length + i)]? = some y := by
    intro i y at_i
    have a : (attemptEdges ⟨h, none⟩ q)[prior.length + i]? = some y := by
      rw [split, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact at_i
    exact ⟨a, (Contracts.Reply.pos_of a).2⟩
  refine ⟨first, fun i y bound at_h => ?_⟩
  obtain ⟨y', at'⟩ : ∃ y', (fork :: suffix)[i]? = some y' := ⟨_, List.getElem?_eq_getElem bound⟩
  have := (first i y' at').2
  rw [at_h] at this
  cases this
  exact at'

/-- From the fork of an emitting attempt, `tid` is the outstanding child until PID 1 reaps it,
and none after: no later fork of the attempt returns (`attempt_fork_window`), and the first reap
passes `tid` exactly (`first_reap_exact`). -/
theorem window_outstanding {h s w} {idx : Nat} {q : Attempt} {tid : Tid} {prior : List Edge}
    {fork : Edge} {suffix : List Edge} {c : Call} (inv : Invariant installed h s w)
    (record : (monAt installed h).attempts[idx]? = some q) (emits : q.emittedReply.isSome = true)
    (child : q.child = some tid) (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) :
    ∀ j x, (fork :: suffix)[j]? = some x →
      ((∀ i y, i ≤ j → (fork :: suffix)[i]? = some y → ¬Reaps tid y) →
        outstandingChild (h.take (q.beginAt + 1 + (prior.length + j) + 1)) = some tid) ∧
      (∀ i y, i ≤ j → (fork :: suffix)[i]? = some y → Reaps tid y →
        outstandingChild (h.take (q.beginAt + 1 + (prior.length + j) + 1)) = none) := by
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have noNext := noEarlierNext_of_quiet valid hsq record
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q record).child tid child
  obtain ⟨noFork, _, _, laterFork, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq
    record split call who nr result (by omega)
  have start := Launch.attempt_begin_no_child installed ⟨h, none⟩ valid hsq record
    (by rw [split]; simp)
  obtain ⟨at_, back⟩ := suffix_at split
  have forkAt : (attemptEdges ⟨h, none⟩ q)[prior.length]? = some fork := by
    simpa using (at_ 0 fork (by simp)).1
  obtain ⟨forkLe, forkAtH⟩ := Contracts.Reply.pos_of forkAt
  have forkLt := (List.getElem?_eq_some_iff.mp forkAtH).1
  have hist : h = (h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1) ++ prior ++
      fork :: (suffix ++ h.drop (q.finishAt.getD h.length + 1)) := by
    calc h = ((h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1) ++
          attemptEdges ⟨h, none⟩ q) ++ h.drop (q.finishAt.getD h.length + 1) := by
            simp [attemptEdges]
      _ = _ := by simp [split, List.append_assoc]
  have baseLen : ((h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1)).length =
      q.beginAt + 1 := by
    simp only [List.length_take]
    omega
  generalize (h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1) = base
    at hist start baseLen
  generalize h.drop (q.finishAt.getD h.length + 1) = rest at hist
  have empty := ChildPremises.outstanding_none_before_fork base prior start noFork
  have hist' : h = (base ++ prior) ++ ((fork :: suffix) ++ rest) := by
    rw [hist]; simp
  have snoc : ∀ j x, (fork :: suffix)[j]? = some x →
      (fork :: suffix).take j ++ [x] = (fork :: suffix).take (j + 1) := by
    intro j x at_j
    rw [List.take_add_one, at_j]
    rfl
  -- edges after the fork return no fork result
  have quiet : ∀ j x, (fork :: suffix)[j + 1]? = some x →
      ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False := by
    intro j x at_j c' n seen who' nr' res'
    exact laterFork x (List.mem_of_getElem? (by simpa using at_j)) c' n seen who' nr' res'
  have born : outstandingChild (base ++ prior ++ (fork :: suffix).take (0 + 1)) = some tid := by
    have one : (fork :: suffix).take (0 + 1) = [fork] := rfl
    rw [one, outstandingChild_snoc, empty]
    simp [childAfter, call, who, nr, result]
    omega
  have prevOf : ∀ j x, (fork :: suffix)[j + 1]? = some x → ∃ p, (fork :: suffix)[j]? = some p := by
    intro j x at_j
    have bound := (List.getElem?_eq_some_iff.mp at_j).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have extend : ∀ j x, (fork :: suffix)[j + 1]? = some x →
      outstandingChild (base ++ prior ++ (fork :: suffix).take (j + 1 + 1)) =
        childAfter (outstandingChild (base ++ prior ++ (fork :: suffix).take (j + 1))) x := by
    intro j x at_j
    rw [← snoc (j + 1) x at_j, ← List.append_assoc, outstandingChild_snoc]
  -- the outstanding child is `tid` until a reap
  have kept : ∀ j x, (fork :: suffix)[j]? = some x →
      (∀ i y, i ≤ j → (fork :: suffix)[i]? = some y → ¬Reaps tid y) →
      outstandingChild (base ++ prior ++ (fork :: suffix).take (j + 1)) = some tid := by
    intro j
    induction j with
    | zero => intro _ _ _; exact born
    | succ j ih =>
      intro x at_j none
      obtain ⟨p, at_p⟩ := prevOf j x at_j
      rw [extend j x at_j, ih p at_p (fun i y le at_i => none i y (by omega) at_i)]
      exact childAfter_keep (quiet j x at_j) (none (j + 1) x (Nat.le_refl _) at_j)
  -- and none from the first reap on: that reap passes `tid` exactly
  have cleared : ∀ j x, (fork :: suffix)[j]? = some x → ∀ i y, i ≤ j →
      (fork :: suffix)[i]? = some y → Reaps tid y →
      outstandingChild (base ++ prior ++ (fork :: suffix).take (j + 1)) = none := by
    intro j
    induction j with
    | zero =>
      intro x at_j i y le at_i reap
      have i0 : i = 0 := by omega
      subst i0
      rw [List.getElem?_cons_zero] at at_i
      cases at_i
      obtain ⟨c', seen, _, nr', _⟩ := reap
      rw [call] at seen
      cases seen
      omega
    | succ j ih =>
      intro x at_j i y le at_i reap
      obtain ⟨p, at_p⟩ := prevOf j x at_j
      rw [extend j x at_j]
      by_cases earlier : ∃ i' y', i' ≤ j ∧ (fork :: suffix)[i']? = some y' ∧ Reaps tid y'
      · obtain ⟨i', y', le', at', reap'⟩ := earlier
        rw [ih p at_p i' y' le' at' reap']
        exact childAfter_none (quiet j x at_j)
      · have none' : ∀ i' y', i' ≤ j → (fork :: suffix)[i']? = some y' → ¬Reaps tid y' :=
          fun i' y' le' at' r' => earlier ⟨i', y', le', at', r'⟩
        have same : i = j + 1 := by
          rcases Nat.lt_or_eq_of_le le with lt | eq
          · exact absurd reap (none' i y (by omega) at_i)
          · exact eq
        subst same
        rw [at_j] at at_i
        cases at_i
        rw [kept j p at_p none']
        have bound := (List.getElem?_eq_some_iff.mp at_j).1
        obtain ⟨c', seen, who', nr', res'⟩ := reap
        obtain ⟨a1, a3⟩ := first_reap_exact valid record noNext emits forkAt call who nr result
          (by omega) (at_ (j + 1) x at_j).1 (by omega) seen who' nr' res'
          (fun i0 y lo' hi' at0 => none' (i0 - (q.beginAt + 1 + prior.length)) y (by omega)
            (back _ y (by omega) (by
              rw [show q.beginAt + 1 + (prior.length + (i0 - (q.beginAt + 1 + prior.length))) = i0
                by omega]
              exact at0)))
        exact childAfter_reap seen who' nr' res' a1 a3
  intro j x at_j
  have bound := (List.getElem?_eq_some_iff.mp at_j).1
  have pre : h.take (q.beginAt + 1 + (prior.length + j) + 1) =
      base ++ prior ++ (fork :: suffix).take (j + 1) := by
    rw [show q.beginAt + 1 + (prior.length + j) + 1 = (base ++ prior).length + (j + 1) by
      simp only [List.length_append]; omega]
    rw [hist', List.take_length_add_append, List.take_append_of_le_length (by omega)]
  rw [pre]
  exact ⟨kept j x at_j, cleared j x at_j⟩

/-- `Lifetime` from `ChildPresentNoFailedWait`: from the fork, `tid` is the outstanding child until
its first reap and none after (`window_outstanding`). While it is outstanding no PID-1 wait4 failed
(`no_failed_wait`) and `Src` holds at every reached source (`srcReached`), so it is in the table;
after the reap `ChildLifetime.domain` leaves no process for it. -/
theorem lifetime_of (Src : List Edge → KernelState → Prop) (present : ChildPresentNoFailedWait Src)
    (srcReached : ∀ {h s w}, Invariant installed h s w → Src h s) : Lifetime := by
  intro h s w idx q tid status prior fork suffix c inv record emits child pipe split call who nr result
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have noNext := noEarlierNext_of_quiet valid hsq record
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q record).child tid child
  obtain ⟨at_, back⟩ := suffix_at split
  have forkAt : (attemptEdges ⟨h, none⟩ q)[prior.length]? = some fork := by
    simpa using (at_ 0 fork (by simp)).1
  intro j x at_j
  have bound := (List.getElem?_eq_some_iff.mp at_j).1
  obtain ⟨keep, gone⟩ := window_outstanding inv record emits child split call who nr result j x at_j
  have absX := (at_ j x at_j).2
  obtain ⟨_, _, _, ⟨v, dst⟩, _⟩ := edge_facts inv absX
  rw [← Contracts.Reply.take_succ_of absX] at dst
  constructor
  · intro there i y le at_i reap
    have absent := ChildPremises.absent_of_no_outstanding dst (gone i y le at_i reap) lo
    rw [absent] at there
    cases there
  · intro none
    refine present dst (srcReached dst) (fun {pre y tail} cut => ?_) tid (keep none) ?_
    · obtain ⟨v', ipre⟩ := dst.prefix pre.length y (by rw [cut]; simp)
      rw [cut, List.take_left] at ipre
      exact srcReached ipre
    · intro x' mem d n seen who' nr' res'
      obtain ⟨K, atK⟩ := List.mem_iff_getElem?.mp mem
      have Klt := (List.getElem?_eq_some_iff.mp atK).1
      rw [List.length_take] at Klt
      have Kin : K < q.beginAt + 1 + (prior.length + j) + 1 := by omega
      rw [List.getElem?_take_of_lt Kin] at atK
      exact no_failed_wait valid record noNext emits forkAt call who nr result (by omega) atK seen
        who' nr' res' (fun i0 y lo' hi' at0 => none (i0 - (q.beginAt + 1 + prior.length)) y
          (by omega) (back _ y (by omega) (by
            rw [show q.beginAt + 1 + (prior.length + (i0 - (q.beginAt + 1 + prior.length))) = i0
              by omega]
            exact at0)))

/-! ## `MarkerReads`

The monitor records the marker at a PID-1 read of the status pipe, after a wait4 that reaped the
attempt's child (`Witnessed.markerRead`, `EarlierReap`). The child's write comes before that reap:
the child is a task at the write, so the process domain makes it the outstanding child there, and
a reap before the write would have cleared it (`window_outstanding`).
`ExecPipes.marker_read_positive` then needs three facts about single edges, routed below. -/

/-- **Routed (write handler).** A one-byte pipe write that returns 1 leaves that pipe's queue
nonempty: on a reply the handler appended the byte; on a resume the blocked write completed. -/
def WriteFills : Prop :=
  ∀ {h : List Edge} {w : Cursor} (e : Edge), Invariant installed h e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    ∀ (c : Call) (file : OpenFile) (id : PipeId), e.call = some c → c.nr = 1 → c.args.arg3 = 1 →
      e.callFile c = some file → file.target = .pipe id → c.result = some 1 →
      Llama2c.pipeBytes e.after id ≠ []

/-- **Routed (read handler).** A PID-1 read of positive count on a nonempty pipe that returns bytes
returns at least one (`Contracts.Sink.read_nonempty`: the result is the consumed length or
`EFAULT`). -/
def ReadPositive : Prop :=
  ∀ {h : List Edge} {w : Cursor} (e : Edge) (id : PipeId) (bytes : ByteArray),
    Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
    MarkerRead e id bytes → Llama2c.pipeBytes e.before id ≠ [] → bytes.size ≠ 0

/-- **Routed (pipe frame: kernel and code).** Between the child's marker write (the edge at
absolute index `q.beginAt + 1 + (prior.length + 1 + earlier.length)`) and PID 1's recorded read of
the status pipe, no edge empties the status queue. The kernel part: only a successful read of the
pipe, or the release of its last description, empties a queue. The code part: the child does not
read the status pipe after its marker write, PID 1 reads it only at the recorded read (the monitor
makes any other PID-1 read with a result `≥ 0` invalid), and PID 1 keeps its read end until then. -/
def StatusFrame : Prop :=
  AtFork fun h q tid status prior _ suffix =>
    ∀ earlier write later, suffix = earlier ++ write :: later →
      (∀ x ∈ earlier, preExecObservation tid status x = none) →
      ∀ c file, write.call = some c → c.tid = tid → c.nr = 1 → c.args.arg3 = 1 →
      write.callFile c = some file → file.target = .pipe status → c.result = some 1 →
      ∀ (r : Nat) (read : Edge) (bytes : ByteArray),
        q.beginAt + 1 + (prior.length + 1 + earlier.length) < r → h[r]? = some read →
        (∀ f, q.finishAt = some f → r ≤ f) → MarkerRead read status bytes → q.marker = some bytes →
        ∀ (n : Nat) (e : Edge), q.beginAt + 1 + (prior.length + 1 + earlier.length) < n → n < r →
          h[n]? = some e → Llama2c.pipeBytes e.before status ≠ [] →
          Llama2c.pipeBytes e.after status ≠ []

/-- A property `Q status e` of each edge strictly between the child's marker write (absolute index
`q.beginAt + 1 + (prior.length + 1 + earlier.length)`) and PID 1's recorded status read `r`, in
the context of `StatusFrame`. -/
def MarkerSpan (Q : PipeId → Edge → Prop) : Prop :=
  AtFork fun h q tid status prior _ suffix =>
    ∀ earlier write later, suffix = earlier ++ write :: later →
      (∀ x ∈ earlier, preExecObservation tid status x = none) →
      ∀ c file, write.call = some c → c.tid = tid → c.nr = 1 → c.args.arg3 = 1 →
      write.callFile c = some file → file.target = .pipe status → c.result = some 1 →
      ∀ (r : Nat) (read : Edge) (bytes : ByteArray),
        q.beginAt + 1 + (prior.length + 1 + earlier.length) < r → h[r]? = some read →
        (∀ f, q.finishAt = some f → r ≤ f) → MarkerRead read status bytes → q.marker = some bytes →
        ∀ (n : Nat) (e : Edge), q.beginAt + 1 + (prior.length + 1 + earlier.length) < n → n < r →
          h[n]? = some e → Q status e

/-- **Routed (kernel, one edge).** A step that empties a pipe's queue while PID 1 still names the
pipe after it is a successful `read`/`readv` of that pipe. (With a description left the pipe is not
released; a write only appends.) -/
def PipeDrain : Prop :=
  ∀ {h : List Edge} {w : Cursor} (e : Edge) (id : PipeId), Invariant installed h e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    Llama2c.pipeBytes e.before id ≠ [] → Llama2c.pipeBytes e.after id = [] →
    ExecPipes.Pid1HoldsPipe e.after id →
    ∃ (c : Call) (file : OpenFile) (n : Int), e.call = some c ∧ (c.nr = 0 ∨ c.nr = 19) ∧
      e.callFile c = some file ∧ file.target = .pipe id ∧ c.result = some n ∧ 0 < n

/-- **Routed (code: child and PID 1).** No edge strictly between the marker write and the recorded
read reads a byte from the status pipe. The child (the only other caller the monitor admits) has
reached its exit; PID 1 reads the status pipe once, and the monitor makes any earlier PID-1 `read`
of it with a result `≥ 0` invalid (before the reap no `waited`; after it the first such read sets
the marker). -/
def StatusReaders : Prop :=
  MarkerSpan fun status e => ∀ (d : Call) (f : OpenFile) (m : Int), e.call = some d →
    (d.nr = 0 ∨ d.nr = 19) → e.callFile d = some f → f.target = .pipe status → d.result = some m →
    0 < m → False

/-- **Routed (code: PID 1's descriptors).** PID 1 keeps a descriptor on the status pipe after each
edge strictly between the marker write and the recorded read (it closes it only after the read). -/
def StatusHeld : Prop :=
  MarkerSpan fun status e => ExecPipes.Pid1HoldsPipe e.after status

/-- `StatusFrame` from the kernel drain fact and the two code facts. -/
theorem statusFrame_of (drain : PipeDrain) (readers : StatusReaders) (held : StatusHeld) :
    StatusFrame := by
  intro h s w idx q tid status prior fork suffix c inv record emits child pipe split call who nr result
  intro earlier write later cut pending c' file atWrite tidEq num len opened target one r read bytes
    lo atR finR mread set n e low high found before
  intro empty
  obtain ⟨_, step, ⟨_, src⟩, _, _⟩ := edge_facts inv found
  have names := held inv record emits child pipe split call who nr result earlier write later cut
    pending c' file atWrite tidEq num len opened target one r read bytes lo atR finR mread set n e low
    high found
  obtain ⟨d, f, m, seen, isRead, opened', target', res, pos⟩ :=
    drain e status src step before empty names
  exact readers inv record emits child pipe split call who nr result earlier write later cut pending
    c' file atWrite tidEq num len opened target one r read bytes lo atR finR mread set n e low high
    found d f m seen isRead opened' target' res pos

/-- `History.inAttempt` (private there): an absolute index inside the attempt's window. -/
theorem in_attempt {h : List Edge} {q : Attempt} {K : Nat} {x : Edge}
    (lt : q.beginAt < K) (fin : ∀ f, q.finishAt = some f → K ≤ f)
    (hx : h[K]? = some x) : (attemptEdges ⟨h, none⟩ q)[K - q.beginAt - 1]? = some x := by
  have lt' : K < h.length := (List.getElem?_eq_some_iff.mp hx).1
  rw [attemptEdges_getElem]
  have inside : q.beginAt + 1 + (K - q.beginAt - 1) ≤ q.finishAt.getD (history h).edges.length := by
    cases hf : q.finishAt with
    | none => simp; omega
    | some f => have := fin f hf; simp; omega
  rw [if_pos inside, show q.beginAt + 1 + (K - q.beginAt - 1) = K by omega]
  exact hx

/-- The caller of an observed call is a task at the source of the edge. -/
theorem call_task {e : Edge} {c : Call} (observed : e.call = some c) :
    ∃ t, e.before.external.task? c.tid = some t := by
  obtain ⟨s, d, u, es⟩ := e
  cases d <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [Edge.call, cur] at observed
    | some tid =>
      cases found : s.external.pendingSyscall? tid with
      | none => simp [Edge.call, cur, found] at observed
      | some ref =>
        simp [Edge.call, cur, found] at observed
        subst c
        obtain ⟨_, task, _⟩ := pendingSyscall_lookup ref
        exact ⟨_, task⟩
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [Edge.call, found] at observed
    | some t =>
      cases ph : t.phase <;> simp [Edge.call, found, ph] at observed
      subst c
      exact ⟨t, found⟩

/-- `MarkerReads` from the routed facts, `Lifetime` and `WaitCompletes`. -/
theorem markerReads_of (completes : WaitCompletes) (fills : WriteFills) (positive : ReadPositive)
    (frame : StatusFrame) : MarkerReads := by
  intro h s w idx q tid status prior fork suffix c inv record emits child pipe split call who nr result
  intro earlier write later cut pending c' file atWrite tidEq num len opened target one bytes set
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have noNext := noEarlierNext_of_quiet valid hsq record
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q record).child tid child
  have quiet := Contracts.Reply.fork_before (completes inv) valid record noNext split call who nr result
  obtain ⟨id, R, read, pipeR, loR, _, finR, atR,
      ⟨W, eW, cW, tid', loW, ltW, atW, callW, whoW, nrW, childW, resW⟩, mread⟩ :=
    ((recAt_monitor installed ⟨h, none⟩).1.wit idx q record).markerRead bytes set
  have sameId : id = status := Option.some.inj (pipeR.symm.trans pipe)
  rw [sameId] at mread
  have sameTid : tid' = tid := Option.some.inj (childW.symm.trans child)
  rw [sameTid] at resW
  -- the write, at attempt index `prior.length + 1 + earlier.length`
  have atK : (attemptEdges ⟨h, none⟩ q)[prior.length + 1 + earlier.length]? = some write := by
    rw [split, cut, List.getElem?_append_right (by omega),
      show prior.length + 1 + earlier.length - prior.length = earlier.length + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  obtain ⟨_, absK⟩ := Contracts.Reply.pos_of atK
  -- the child is a task at the source of its write, so it is the outstanding child there
  have out : outstandingChild (h.take (q.beginAt + 1 + (prior.length + 1 + earlier.length))) =
      some tid := by
    obtain ⟨v, src⟩ := inv.prefix _ write absK
    obtain ⟨t, found⟩ := call_task atWrite
    rw [tidEq] at found
    rcases src.endpoint.refined.lifetime.domain.task tid
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)) with init | out
    · have val : tid.val = 1 := by rw [init]; rfl
      omega
    · exact out.symm
  -- the reap comes after the write
  have order : prior.length + 1 + earlier.length < W - q.beginAt - 1 := by
    have inW := in_attempt loW (fun f eq => Nat.le_trans (Nat.le_of_lt ltW) (finR f eq)) atW
    rw [split] at inW
    apply Nat.lt_of_not_le
    intro early
    by_cases inPrior : W - q.beginAt - 1 < prior.length
    · rw [List.getElem?_append_left inPrior] at inW
      exact (quiet eW (List.mem_of_getElem? inW) cW callW whoW).1 nrW
    · rw [List.getElem?_append_right (by omega)] at inW
      generalize hi : W - q.beginAt - 1 - prior.length = i at inW
      rcases Nat.lt_or_eq_of_le (show i ≤ earlier.length + 1 by omega) with small | eq1
      · have bound : earlier.length < (fork :: suffix).length := by rw [cut]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨x, atX⟩ : ∃ x, (fork :: suffix)[earlier.length]? = some x :=
          ⟨_, List.getElem?_eq_getElem bound⟩
        have gone := (window_outstanding inv record emits child split call who nr result
          earlier.length x atX).2 i eW (by omega) inW ⟨cW, callW, whoW, nrW, resW⟩
        rw [show q.beginAt + 1 + (prior.length + earlier.length) + 1 =
          q.beginAt + 1 + (prior.length + 1 + earlier.length) by omega, out] at gone
        cases gone
      · subst eq1
        rw [cut, List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero] at inW
        obtain rfl := Option.some.inj inW
        rw [atWrite] at callW
        cases callW
        rw [whoW] at tidEq
        have val : tid.val = 1 := by rw [← tidEq]; rfl
        omega
  have kr : q.beginAt + 1 + (prior.length + 1 + earlier.length) < R := by omega
  obtain ⟨d, hd⟩ : ∃ d, R = q.beginAt + 1 + (prior.length + 1 + earlier.length) + d + 1 :=
    ⟨R - (q.beginAt + 1 + (prior.length + 1 + earlier.length)) - 1, by omega⟩
  have readAt : h[q.beginAt + 1 + (prior.length + 1 + earlier.length) + d + 1]? = some read := by
    rw [← hd]; exact atR
  obtain ⟨_, stepK, ⟨_, srcK⟩, _, _⟩ := edge_facts inv absK
  obtain ⟨_, stepR, ⟨_, srcR⟩, _, _⟩ := edge_facts inv atR
  exact ExecPipes.marker_read_positive inv.reached absK readAt
    (fills write srcK stepK c' file status atWrite num len opened target one)
    (fun n e low high found => frame inv record emits child pipe split call who nr result earlier write
      later cut pending c' file atWrite tidEq num len opened target one R read bytes kr atR finR mread
      set n e low (by omega) found)
    mread (positive read status bytes srcR stepR mread)

/-- The `ForkFacts` of a selected fork from the residuals. -/
theorem forkFacts_of (completes : WaitCompletes) (lifetime : Lifetime) (waitArgs : WaitArgs)
    (voluntary : NoVoluntaryExits) (fatal : FatalOnlyKills) (marker : MarkerReads)
    {h s w idx q tid status} (inv : Invariant installed h s w)
    (record : (monAt installed h).attempts[(idx : Nat)]? = some q) (emits : q.emittedReply.isSome = true)
    (child : q.child = some tid) (pipe : q.pipes[2]? = some status)
    {prior fork suffix c} (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) :
    ChildPremises.Assembly.ForkFacts h q tid status prior fork suffix := by
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have later := noEarlierNext_of_quiet valid hsq record
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q record).child tid child
  obtain ⟨noVol1, noVol2, noVol3⟩ := voluntary inv record emits child pipe split call who nr result
  obtain ⟨fatal1, fatal2, fatal3⟩ := fatal inv record emits child pipe split call who nr result
  exact {
    fresh := fork_fresh inv record split call who nr result lo
    beforeFork := Contracts.Reply.fork_before (completes inv) valid record later split call who nr result
    uniqueKill := Contracts.Reply.fork_unique_kill valid record later split
    lifetime := lifetime inv record emits child pipe split call who nr result
    waitRegisters := fork_waitRegisters inv split
    waitCall := waitArgs inv record emits child pipe split call who nr result
    pendingExit := fun seen => killedOrLoader_of_split (noVol1 seen) (fatal1 seen)
    untilOutcome := fun earlier edge later o cut pending obs =>
      killedOrLoader_of_split (noVol2 earlier edge later o cut pending obs)
        (fatal2 earlier edge later o cut pending obs)
    blockedExit := fun earlier edge later cut pending obs =>
      killedOrLoader_of_split (noVol3 earlier edge later cut pending obs)
        (fatal3 earlier edge later cut pending obs)
    markerRead := marker inv record emits child pipe split call who nr result }

/-- `GateContract.childOutcome` from the reached invariant and the residuals, through
`ChildPremises.Assembly.childOutcome_of_fork_facts`. -/
theorem childOutcome_of
    (reached : ∀ {h s}, BootPrefix installed h s → PermittedCalls installed h →
      ∃ w, Invariant installed h s w)
    (completes : WaitCompletes) (lifetime : Lifetime) (waitArgs : WaitArgs)
    (voluntary : NoVoluntaryExits) (fatal : FatalOnlyKills) (marker : MarkerReads) :
    ChildOutcome installed :=
  ChildPremises.Assembly.childOutcome_of_fork_facts reached
    fun inv record emits child pipe _ _ _ _ split call who nr result =>
      forkFacts_of completes lifetime waitArgs voluntary fatal marker inv record emits child pipe
        split call who nr result

/-- `GateContract.childOutcome` from the routed facts: kernel (`Pid1NoStaleWait`,
`Pid1WaitRelease`, `ChildPresentNoFailedWait`, `PipeDrain`), handler (`WriteFills`,
`ReadPositive`), code (`StatusReaders`, `StatusHeld`) and the child's exits (`NoVoluntaryExits`,
`FatalOnlyKills`). -/
theorem childOutcome_of_routed
    (reached : ∀ {h s}, BootPrefix installed h s → PermittedCalls installed h →
      ∃ w, Invariant installed h s w)
    (noStale : Pid1NoStaleWait) (release : Pid1WaitRelease)
    (Src : List Edge → KernelState → Prop) (present : ChildPresentNoFailedWait Src)
    (srcReached : ∀ {h s w}, Invariant installed h s w → Src h s) (voluntary : NoVoluntaryExits) (fatal : FatalOnlyKills)
    (fills : WriteFills) (positive : ReadPositive) (drain : PipeDrain) (readers : StatusReaders)
    (held : StatusHeld) : ChildOutcome installed :=
  childOutcome_of reached (waitCompletes_of release) (lifetime_of Src present srcReached)
    (waitArgs_of noStale) voluntary fatal
    (markerReads_of (waitCompletes_of release) fills positive (statusFrame_of drain readers held))

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
