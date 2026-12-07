import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkDecisions
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Pending
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.HandlerStorage
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecLookup
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExit

/-! # `ExecReplyPath` without `Machine.Invariant`

`Machine/Extra/ChildPathProgress.lean:262` takes
`ExecReplyPath` inside the induction. The reply to the setup child's own `execve` ends in one of
three outcomes (`.restores` is excluded by `KernelFrame.childExecveFilesFilters`, `.blocked` by
`not_blocked`: the caller is its group's only thread, so the peer branch never runs):
* `.executes`: the path state's saved path (`PathState.saved`) gives
  `stable_of_pending`, so the handler copies `/engine`, which resolves to inode 4
  (`open_engine`), and the commit installs it (`exec_read`): `childExecutable u tid = some 4`.
  Adapted from `Sub/ExecIsolation/ExecFrame.lean` (`exec_outside_core`, which imports `ImageParts`);
* `.exits`: the caller is gone or in exit work (`exiting_target`);
* `.returns`: before the commit `Execve.execute` writes only the caller's RLIMIT_NPROC flag and
  rseq flag (`execute_returns`, adapted from `Sub/ExecIsolation/ExecReply.lean`'s `execute_reply`),
  and without live KVM objects the driver sweep is the identity. So, unless a copy grew a stack and
  the call ran again on the grown kernel, the result kernel is the source, the source with the
  caller's flag cleared, or that with its rseq flag set: the same saved entry and the same
  memory, and
  the `PathState.child_return` keeps the path state.

The one open fact is `ExecNoGrowth`: no copy of the setup child's `execve` grows a stack
(reduced in `Sub/ExecIsolation/ExecNoGrowth.lean` to the commit, `CompleteNoGrowth`). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReplyPathProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs
open Extra Extra.ChildTrack KernelFrame
open Sub.ChildExecPath

/-- The target of `Machine/Extra/ChildPathProgress.lean:262`,
verbatim: the reply to the setup child's own execve that leaves the walk in setup either ends its
user execution or keeps its path state (a failed execve keeps the old space). -/
def ExecReplyPath : Prop := ∀ {h s w u d es tid p j n}, Invariant installed h s w → SourceFacts h s →
  tid ≠ pid1 → outstandingChild h = some tid → PathState s tid →
  Holds rules tid p (.setup j) s → Holds rules tid p (.setup n) u →
  ChildExecReply s u tid d es → Outside u tid ∨ PathState u tid

/-- No copy made by the setup child's pending `execve` grows a stack. Every byte the handler's
copies check is readable in the child's space: the path word at `0x407105`, the argv slots at
`0x447bb0` and the empty environment vector at `0x4070d8` (`ArgRows`), and the argv strings with
their eight-byte string words, inside `0x4070d8..0x407138` (`ArgumentLiterals`); so
`checkStackGrowthFor` returns at its accessible-prefix test. Proved in
`Sub/ExecIsolation/ExecNoGrowth.lean` (`execNoGrowth_of`) modulo the commit (`CompleteNoGrowth`). -/
def ExecNoGrowth : Prop :=
  ∀ {h : List Edge} {s : KernelState} {tid : Tid} (call : KernelData.PendingSyscall s.external tid),
    SourceFacts h s → tid ≠ pid1 → PathState s tid → s.external.pendingSyscall? tid = some call →
    Engine.syscallNumber call.entry.context = 59 →
    ∀ (c : Context) (space start count remaining : Nat), c.kernel = s.external →
      (Execve.execute (Engine.syscallArguments call.entry.context)).run c ≠
        .error (.input (.grewStack space start count remaining))

/-! ## `.executes` and `.exits` -/

-- Adapted from Sub/ExecIsolation/ExecFrame.lean (`exec_outside_core`), with the path from
-- `stable_of_pending`.
/-- A committed exec of the setup child installs inode 4. -/
theorem executes_outside {h s w u es tid answers} {r : Syscalls.Result} {ip sp : Nat}
    (inv : Invariant installed h s w) (mi : MachineInv s) (other : tid ≠ pid1) (old : PathState s tid)
    (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .executes ip sp)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Outside u tid := by
  have saved := old.saved mi other call nr
  obtain ⟨S, start, grow, literal⟩ := stable_of_pending mi other call (saved.address call) saved.1
  obtain ⟨v, ⟨hS, tree⟩, _, holds⟩ := exec_read mi call nr ran out
    (S := fun k => S k ∧ k.fileSystem = s.external.fileSystem) ⟨start, rfl⟩
    (fun held failed boundary => ⟨grow held.1 failed boundary, by
      unfold StackGrowth.grow; split <;> exact held.2⟩)
  have isEngine : v.path = enginePath :=
    (literal v.kernel hS v.space v.allocation v.path holds.space holds.copied).trans
      (by decide : pathBytes = enginePath)
  have opened := holds.opened
  rw [isEngine] at opened
  have file4 : v.file.file = 4 :=
    open_engine inv (holds.openingFiles.trans tree) opened
  obtain ⟨t, row, exe⟩ := holds.executable_file
  have handled := KernelFrame.childExecveFilesFilters mi call nr ran
  have completed := KernelFrame.completion handled.1.1.ready handled.2 done_
  intro task after
  left
  obtain ⟨prior, was, keeps⟩ := completed.child.tasks tid task after
  cases Option.some.inj (row.symm.trans was)
  change ((u.external.task? tid).bind (fun t => u.external.space? t.space)).bind (·.executable) =
    some 4
  rw [after, Option.bind_some, keeps.1, completed.child.exe, exe, file4]

-- Adapted from Sub/ChildExecPath/Outside.lean (`outside_of_exits`).
theorem exits_outside {s u : KernelState} {tid r es} (out : r.outcome = .exits)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Outside u tid := by
  intro t hit
  rcases exiting_target out done_ with absent | ⟨task, work, found, phase⟩
  · cases absent.symm.trans hit
  · cases Option.some.inj (hit.symm.trans found); exact .inr ⟨work, phase⟩

/-! ## The handler before the commit -/

/-- What a run of `execve` from `k0` leaves: it does not block, and an errno return leaves `k0`,
`k0` with the caller's RLIMIT_NPROC flag cleared, or that row with its rseq refresh requested. -/
abbrev ReturnPost (k0 : KernelData) (tid : Tid) (task : Task) (out : Outcome) (g : KernelData) : Prop :=
  out ≠ .blocked ∧ ∀ v, out = .returns v → g = k0 ∨
    g = k0.setTask tid (LinuxLemmas.Execve.limitCleared task) ∨
    g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))

set_option maxHeartbeats 3200000 in
-- Adapted from Sub/ExecIsolation/ExecReply.lean (`execute_reply`), with `ReturnPost`.
/-- `execve` by the lone gate child, from the kernel `k0` the handler starts in. -/
theorem execute_returns {k0 : KernelData} {tid : Tid} {task init : Task} {raw : RawArguments}
    (sockets : OnlyVsockSockets k0) (current : k0.current = some tid)
    (found : k0.task? tid = some task) (child : tid ≠ pid1)
    (leader : task.process.leaderTid = tid)
    (only : ∀ other t, k0.task? other = some t → other = tid ∨ other = pid1)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid)
    (initFound : k0.task? pid1 = some init) (apart : init.process ≠ task.process)
    (holds : init.holdsResources = true) (differs : init.fileTable ≠ task.fileTable) :
    Outcomes (fun g => g = k0) (ReturnPost k0 tid task) (Execve.execute raw) := by
  let cleared := k0.setTask tid (LinuxLemmas.Execve.limitCleared task)
  have elsewhere (other : Tid) (ne : other ≠ tid) :
      (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = k0.task? other := by
    rw [task?_setTask, ite_eq_right (fun eq => ne eq.symm)]
  have ret0 : ∀ value g, g = k0 → ReturnPost k0 tid task (.returns value) g := by
    rintro value g rfl
    exact ⟨(by intro bad; cases bad), fun _ _ => .inl rfl⟩
  have ret1 : ∀ value g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) →
      ReturnPost k0 tid task (.returns value) g := by
    rintro value g rfl
    exact ⟨(by intro bad; cases bad), fun _ _ => .inr (.inr rfl)⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ value g, g = cleared →
      ReturnPost k0 tid task (.returns value) g := by
    rintro value g rfl
    exact ⟨(by intro bad; cases bad), fun _ _ => .inr (.inl rfl)⟩
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf : ∀ work, Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (ReturnPost k0 tid task) (Execve.complete work) := by
    intro work ctx last out at1 ran
    have eq1 : ctx.kernel = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := at1
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by rw [task?_setTask, ite_eq_left rfl]
    have only1 : ∀ other t, (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = some t →
        other = tid ∨ other = pid1 := by
      intro other t got
      by_cases same : other = tid
      · exact .inl same
      · exact only other t (elsewhere other same ▸ got)
    have initFound1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? pid1 = some init := by
      rw [elsewhere pid1 (Ne.symm child)]
      exact initFound
    rcases complete_run (ctx := ctx) (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (init := init)
        (by rw [eq1]; exact fun id sock got => sockets id sock got) (by rw [eq1]; exact current)
        (by rw [eq1]; exact found1) child leader (by rw [eq1]; exact only1)
        (by rw [eq1]; exact initFound1) apart holds differs ran with
      ⟨_, exits⟩ | ⟨_, ip, sp, executes⟩
    · subst exits
      exact ⟨(by intro bad; cases bad), (by intro _ bad; cases bad)⟩
    · subst executes
      exact ⟨(by intro bad; cases bad), (by intro _ bad; cases bad)⟩
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty =
      true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [alone a b was same]
  intro ctx last out start ran
  exact Outcomes.execute (T := ReturnPost k0 tid task) (raw := raw) current found peersEmpty
    ret0 retL ret1 leaf start ran

/-! ## The dispatch -/

/-- One run of a body that never grows a stack from `k0`: `growingStacks` runs it once. -/
theorem retry_once {α : Type} {body : SysM α} {k0 : KernelData}
    (no : ∀ (c : Context) (space start count remaining : Nat), c.kernel = k0 →
      body.run c ≠ .error (.input (.grewStack space start count remaining)))
    {ctx last : Context} {v : α} (start : ctx.kernel = k0)
    (ran : (growingStacks body).run ctx = .ok (v, last)) :
    ∃ c mid, c.kernel = k0 ∧ body.run c = .ok (v, mid) ∧ last.kernel = mid.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  conv at ran => lhs; whnf
  split at ran
  · rename_i grew
    exact (no { ctx with failedGrowths := some [] } _ _ _ _ start grew).elim
  · rename_i val mid accepted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    refine ⟨_, mid, ?_, accepted, rfl⟩
    exact start
  · contradiction

/-- The dispatch of a handler: its run from the source kernel gives the result's outcome, and the
driver sweep keeps the kernel when no KVM object is live. -/
theorem dispatch_exact {k : KernelData} {nr raw answers cpu result handler}
    (catalogAt : catalog.lookup nr = some handler)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    ∃ mid, (handler raw).run {kernel := k, answers, cpu} = .ok (result.outcome, mid) ∧
      (VM.NoKvm mid.kernel → result.kernel = mid.kernel) := by
  unfold Syscalls.execute at ran
  rw [catalogAt] at ran
  obtain ⟨last, wrapped, finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out, mid, act, tail⟩ := run_bind_ok wrapped
  dsimp only at tail
  split at tail
  · rename_i value
    obtain ⟨t, c1, lookup, tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask lookup).1] at tail
    obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok tail
    obtain ⟨hout, hlast⟩ := Prod.mk.inj (Except.ok.inj tail)
    rw [← hout, ← hlast]
    refine ⟨mid, act, fun free => ?_⟩
    change Kvm.releaseUnheld _ mid = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ free.allKvmReferenced] at sweep
    exact congrArg Context.kernel (Prod.mk.inj (Except.ok.inj sweep)).2.symm
  · obtain ⟨hout, hlast⟩ := Prod.mk.inj (Except.ok.inj tail)
    rw [← hout, ← hlast]
    exact ⟨mid, act, fun _ => rfl⟩

/-- The child's facts at the handler's start (as in `exec_reply_frame`). -/
theorem child_start {s : KernelState} {tid : Tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59) :
    tid ≠ pid1 ∧ call.task.process.leaderTid = tid ∧
      (∀ other t, s.external.task? other = some t → other = tid ∨ other = pid1) ∧
      ∃ init, s.external.task? pid1 = some init ∧ init.holdsResources = true ∧
        init.fileTable ≠ call.task.fileTable ∧ init.process ≠ call.task.process := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [nr] at listed
    exact absurd listed (by decide)
  obtain ⟨_, only, init, initFound, holds, differs, apart⟩ := KernelFrame.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have leader : call.task.process.leaderTid = tid := by
    rw [facts.leaders tid call.task found]
    rfl
  exact ⟨child, leader, only, init, initFound, holds, differs, apart⟩

/-- The reply to the gate child's `execve` never blocks. -/
theorem not_blocked {s : KernelState} {answers : List Syscalls.Answer} {tid : Tid}
    {r : Syscalls.Result} (call : KernelData.PendingSyscall s.external tid) (mi : MachineInv s)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.outcome ≠ .blocked := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨child, leader, only, init, initFound, holds, differs, apart⟩ := child_start mi call nr
  rw [nr] at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  obtain ⟨mid, body, _⟩ := dispatch_exact which ran
  exact Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
    (Q := fun out _ => out ≠ .blocked)
    (fun g id start count permissions kind held =>
      ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
        held.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
    (fun {ctx l v} held stage => by
      obtain ⟨quiet, sockets⟩ := held
      have lookup : ∀ x, ctx.kernel.task? x = s.external.task? x := fun x => by
        simp only [KernelData.task?, quiet.tasks]
      have alone : ∀ other t', ctx.kernel.task? other = some t' →
          t'.process = call.task.process → other = tid := by
        intro other t' got same
        rcases only other t' ((lookup other).symm.trans got) with mine | isInit
        · exact mine
        · subst isInit
          obtain rfl : init = t' :=
            Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
          exact (apart same).elim
      exact (execute_returns (init := init) sockets (quiet.current.trans current)
        ((lookup tid).trans found) child leader
        (fun other t' got => only other t' ((lookup other).symm.trans got)) alone
        ((lookup _).trans initFound) apart holds differs rfl stage).1)
    ⟨.refl _, mi.sockets⟩ body

/-- An errno return of the gate child's `execve` whose copies grow no stack leaves the source
kernel, the source with the caller's RLIMIT_NPROC flag cleared, or that row with its rseq refresh
requested. -/
theorem returns_kernel {s : KernelState} {answers : List Syscalls.Answer} {tid : Tid}
    {r : Syscalls.Result} {val : BitVec 64} (call : KernelData.PendingSyscall s.external tid)
    (mi : MachineInv s) (nr : Engine.syscallNumber call.entry.context = 59)
    (no : ∀ (c : Context) (space start count remaining : Nat), c.kernel = s.external →
      (Execve.execute (Engine.syscallArguments call.entry.context)).run c ≠
        .error (.input (.grewStack space start count remaining)))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .returns val) :
    r.kernel = s.external ∨ r.kernel = s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task) ∨
      r.kernel = s.external.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)) := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨child, leader, only, init, initFound, holds, differs, apart⟩ := child_start mi call nr
  have alone : ∀ other t', s.external.task? other = some t' →
      t'.process = call.task.process → other = tid := by
    intro other t' got same
    rcases only other t' got with mine | isInit
    · exact mine
    · subst isInit
      obtain rfl : init = t' := Option.some.inj (initFound.symm.trans got)
      exact (apart same).elim
  have ran' := ran
  rw [nr] at ran'
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  obtain ⟨mid, body, sweep⟩ := dispatch_exact which ran'
  rw [out] at body
  obtain ⟨c, mid', start, once, same⟩ := retry_once no rfl body
  have post := (execute_returns (init := init) mi.sockets current found child leader only alone
    initFound apart holds differs start once).2 val rfl
  have free : VM.NoKvm mid.kernel := by
    rw [same]
    rcases post with eq | eq | eq
    · rw [eq]; exact mi.pid1.noKvm
    · rw [eq]; exact ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩
    · rw [eq]; exact ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩
  rw [sweep free, same]
  exact post

/-- The errno return keeps the caller's saved entry and the child's memory. -/
theorem returns_frame {s : KernelState} {tid : Tid} {r : Syscalls.Result}
    (call : KernelData.PendingSyscall s.external tid)
    (kernel : r.kernel = s.external ∨
      r.kernel = s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task) ∨
      r.kernel = s.external.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task))) :
    (∀ caller : KernelData.PendingSyscall r.kernel tid, caller.entry = call.entry) ∧
      ParentFileMemory s.external r.kernel := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  rcases kernel with eq | eq | eq
  · rw [eq]
    refine ⟨fun caller => ?_, .refl _⟩
    obtain ⟨_, got, tag⟩ := pendingSyscall_lookup caller
    have eqT : caller.task = call.task := Option.some.inj (got.symm.trans found)
    have ph : caller.task.phase = call.task.phase := by rw [eqT]
    exact Task.Phase.syscall.inj (tag.symm.trans (ph.trans phase))
  -- The cleared row, and its rseq refresh, keep the caller's phase and space.
  all_goals
    rw [eq]
    refine ⟨fun caller => ?_, .of_parent (.of_same (PageStep.setTask _ _ _ found rfl) ⟨rfl, rfl⟩)⟩
    obtain ⟨_, got, tag⟩ := pendingSyscall_lookup caller
    rw [task?_setTask, ite_eq_left rfl] at got
    have ph : caller.task.phase = call.task.phase := by rw [← Option.some.inj got] <;> rfl
    exact Task.Phase.syscall.inj (tag.symm.trans (ph.trans phase))

/-! ## The claim -/

/-- `ExecReplyPath` from `ExecNoGrowth`. -/
theorem execReplyPath_of (noGrowth : ExecNoGrowth) : ExecReplyPath := by
  intro h s w u d es tid p j n inv src other live old held _ reply
  obtain ⟨answers, rfl, call, r, pending, nr, ran, done_⟩ := reply
  cases out : r.outcome with
  | executes ip sp => exact .inl (executes_outside inv src.machine other old call nr ran out done_)
  | exits => exact .inl (exits_outside out done_)
  | blocked => exact (not_blocked call src.machine nr ran out).elim
  | restores context fp =>
    exact ((KernelFrame.childExecveFilesFilters src.machine call nr ran).2 context fp out).elim
  | returns val =>
    have kernel := returns_kernel call src.machine nr
      (noGrowth call src other old pending nr) ran out
    obtain ⟨entry, mem⟩ := returns_frame call kernel
    exact .inr (old.child_return src.machine other held call pending ran out entry mem done_)

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReplyPathProof
