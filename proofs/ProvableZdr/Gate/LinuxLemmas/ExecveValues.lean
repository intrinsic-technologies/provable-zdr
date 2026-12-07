import ProvableZdr.Gate.LinuxLemmas.ExecveTrace

/-!
# The values a lone caller's `execve` reads (lean-x86)

`LinuxLemmas.ExecveTrace.execute_cases` forgets what the call read. The gate's exec evidence (the image
the child installs, the file a loader death names) needs those values: the path, the file the
lookup found, the launch record, the strings, the decoded file, the interpreter, the loader's
choices and the pending exec. `execute_values` is that walk, for any outcome but a return: the run
reaches `Execve.complete work` from the caller's row with the RLIMIT_NPROC flag cleared and the rseq
refresh requested, with the event log unchanged.
-/

namespace ProvableZdr.Gate.LinuxLemmas.Execve.Values
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.LinuxLemmas.Execve

/-! ## Primitive runs -/

private theorem run_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx last : Context} {v : β}
    (ran : (a >>= f).run ctx = .ok (v, last)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact ⟨x, mid, rfl, ran⟩

private theorem run_get_bind {β : Type} {f : Context → SysM β} {ctx last : Context} {v : β}
    (ran : (get >>= f).run ctx = .ok (v, last)) : (f ctx).run ctx = .ok (v, last) := by
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran

private theorem run_getCurrent {ctx last : Context} {tid : Tid}
    (ran : getCurrent.run ctx = .ok (tid, last)) : last = ctx ∧ ctx.kernel.current = some tid := by
  unfold getCurrent at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

private theorem run_getCurrentTask {ctx last : Context} {task : Task}
    (ran : getCurrentTask.run ctx = .ok (task, last)) :
    last = ctx ∧ ctx.kernel.currentTask? = some task := by
  unfold getCurrentTask at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

private theorem run_getAddressSpace {ctx last : Context} {space : AddressSpace}
    (ran : getAddressSpace.run ctx = .ok (space, last)) :
    last = ctx ∧ ctx.kernel.currentSpace? = some space := by
  unfold getAddressSpace at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

private theorem run_getProcess {ctx last : Context} {p : Process}
    (ran : getProcess.run ctx = .ok (p, last)) :
    last = ctx ∧ ctx.kernel.currentProcess? = some p := by
  unfold getProcess at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

private theorem run_require {α : Type} {r : Recorded α} {fact : MissingFact} {ctx last : Context} {v : α}
    (ran : (r.require fact).run ctx = .ok (v, last)) : r.toOption = some v ∧ last = ctx := by
  unfold Recorded.require liftRequire Recorded.requireExcept at ran
  unfold Recorded.toOption
  split at ran
  · rename_i value eq
    split at eq
    · cases eq
      cases ran
      exact ⟨by assumption, rfl⟩
    · cases eq
  · cases ran

private theorem run_modifyCurrentTask {f : Task → Task} {ctx last : Context} {v : Unit}
    (ran : (modifyCurrentTask f).run ctx = .ok (v, last)) :
    ∃ tid task, ctx.kernel.current = some tid ∧ ctx.kernel.task? tid = some task ∧
      last.kernel = ctx.kernel.setTask tid (f task) ∧ last.events = ctx.events := by
  unfold modifyCurrentTask at ran
  obtain ⟨tid, c1, first, rest1⟩ := run_bind_ok ran
  obtain ⟨eq1, current⟩ := run_getCurrent first
  subst eq1
  obtain ⟨task, c2, second, rest2⟩ := run_bind_ok rest1
  obtain ⟨eq2, found⟩ := run_getCurrentTask second
  subst eq2
  refine ⟨tid, task, current, ?_, ?_, ?_⟩
  · simpa only [KernelData.currentTask?, current, Option.bind_some] using found
  · cases rest2
    rfl
  · cases rest2
    rfl

/-- A refused load returns, or stops: it never ends in another outcome. -/
private theorem refuse_never {failure : Loader.Failure} {ctx last : Context} {out : Outcome}
    (notReturn : ∀ v, out ≠ .returns v) (ran : (refuse failure).run ctx = .ok (out, last)) : False := by
  cases failure <;> cases ran <;> exact notReturn _ rfl

/-- The loader's choices a reply gives are possible for the decoded file. -/
theorem choice_possible {executable : Loader.Executable} {ctx last : Context} {choice : Loader.Choice}
    (ran : (Execve.Choice.read executable).run ctx = .ok (choice, last)) :
    choice.Possible executable := by
  unfold Execve.Choice.read at ran
  repeat' (first
    | (obtain ⟨_, _, _, ran⟩ := run_bind_ok ran)
    | (split at ran <;> (try (cases ran; done)) <;>
        (try (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad; done))))
  all_goals
    try simp -zeta only at ran
    extract_lets -underBinder ch jp at ran
    split at ran
    · rename_i ok
      simp -zeta only [jp] at ran
      have eq := (Prod.mk.inj (Except.ok.inj ran)).1
      rw [← eq]; exact ok
    · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
      cases bad

/-! ## Rows -/

theorem cleared_currentTask {k : KernelData} {tid : Tid} {task : Task} (current : k.current = some tid) :
    (k.setTask tid (limitCleared task)).currentTask? = some (limitCleared task) := by
  show (k.setTask tid (limitCleared task)).current.bind (k.setTask tid (limitCleared task)).task? = _
  rw [show (k.setTask tid (limitCleared task)).current = some tid from current, Option.bind_some,
    task?_setTask, if_pos rfl]

theorem cleared_currentProcess {k : KernelData} {tid : Tid} {task : Task} (current : k.current = some tid)
    (found : k.task? tid = some task) :
    (k.setTask tid (limitCleared task)).currentProcess? = k.currentProcess? := by
  unfold KernelData.currentProcess?
  rw [cleared_currentTask current]
  simp only [KernelData.currentTask?, current, Option.bind_some, found]
  rfl

/-! ## The values -/

/-- What a lone caller's `execve` read on its way to `Execve.complete work`. -/
def Values (raw : RawArguments) (ctx : Context) (tid : Tid) (task : Task) (out : Outcome)
    (last : Context) : Prop :=
  ∃ (allocation : Files.CopyPathAllocation) (space : AddressSpace) (path : List UInt8)
    (opening opened : Context) (file : Files.StatResult.FoundFile) (process : Process)
    (configuration : Loader.Configuration) (stackLimit : ResourceLimit) (copying copied : Context)
    (input : Loader.Input) (contents : FileContents) (executable : Loader.Executable)
    (interpreter : Option Loader.Interpreter) (choice : Loader.Choice) (work : PendingExec)
    (mid : Context),
    ctx.kernel.currentSpace? = some space ∧
    Files.copyPath space ctx.kernel.backing raw.arg1.toNat allocation = .copied path ∧
    (opening.kernel = ctx.kernel ∨ opening.kernel = ctx.kernel.setTask tid (limitCleared task)) ∧
    (openExecutable path none).run.run opening = .ok (.ok file, opened) ∧
    opened.kernel = opening.kernel ∧
    ctx.kernel.currentProcess? = some process ∧
    ctx.kernel.hostFacts.settings.configuration.toOption = some configuration ∧
    (launchFor ctx.kernel configuration (limitCleared task) process).keptStackLimit.toOption =
      some stackLimit ∧
    copying.kernel = opening.kernel ∧
    (LinuxLemmas.Execve.input path raw.arg2.toNat raw.arg3.toNat
      (launchFor ctx.kernel configuration (limitCleared task) process).stackLimit
      (Loader.argumentCopyMayFail (launchFor ctx.kernel configuration (limitCleared task) process))).run.run
        copying = .ok (.ok input, copied) ∧
    ctx.kernel.fileSystem.contents.get? file.file = some contents ∧
    Loader.readExecutableFile contents ctx.kernel.backing = .ok executable ∧
    (executable.interpreterHeader.isSome = false → interpreter = none) ∧
    choice.Possible executable ∧
    ((work = .install file.file executable input choice
        (Loader.layout executable input (launchFor ctx.kernel configuration (limitCleared task) process)
          choice) stackLimit interpreter ∧
      (Loader.layout executable input (launchFor ctx.kernel configuration (limitCleared task) process)
          choice).failure executable input
        (launchFor ctx.kernel configuration (limitCleared task) process) choice interpreter = none) ∨
      work = .killed file.file (interpreter.map (·.file))) ∧
    mid.kernel = ctx.kernel.setTask tid (Rseq.scheduleRefresh (limitCleared task)) ∧
    mid.events = ctx.events ∧
    (Execve.complete work).run mid = .ok (out, last)

set_option hygiene false in
/-- Close a branch whose run cannot end in `out`: a stop, a return, or a refusal. -/
local macro "dead" : tactic => `(tactic| first
  | (cases ran; done)
  | (cases ran; exact (notReturn _ rfl).elim)
  | exact (refuse_never notReturn ran).elim
  | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad; done)
  | (dsimp -zeta only at ran; cases ran; done)
  | (dsimp -zeta only at ran; cases ran; exact (notReturn _ rfl).elim)
  | (dsimp -zeta only at ran; exact (refuse_never notReturn ran).elim))

set_option maxHeartbeats 4000000 in
/-- The values a lone caller's `execve` reads, for any outcome but a return: the run reaches
`Execve.complete work` from the caller's row with the RLIMIT_NPROC flag cleared and the rseq refresh
requested, with the event log unchanged. -/
theorem execute_values {raw : RawArguments} {ctx last : Context} {out : Outcome} {tid : Tid}
    {task : Task} (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (alone : ((ctx.kernel.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    (notReturn : ∀ v, out ≠ .returns v)
    (ran : (Execve.execute raw).run ctx = .ok (out, last)) : Values raw ctx tid task out last := by
  have task0 : ctx.kernel.currentTask? = some task := by
    simp only [KernelData.currentTask?, current, Option.bind_some, found]
  unfold Execve.execute at ran
  -- the caller's RLIMIT_NPROC flag
  obtain ⟨t0, c0, got0, ran⟩ := run_bind_ok ran
  obtain ⟨eq0, cur0⟩ := run_getCurrentTask got0
  subst c0
  have eqT : t0 = task := Option.some.inj (cur0.symm.trans task0)
  subst t0
  -- the reply's leading error
  obtain ⟨err, c1, got1, ran⟩ := run_bind_ok ran
  have v1 : Trace.calmView c1 = Trace.calmView ctx := Trace.Calm.peekError got1
  extract_lets -underBinder jpA at ran
  split at ran
  · dead
  try simp -zeta only [jpA] at ran
  -- the path allocation and the path check
  obtain ⟨allocation, c2, got2, ran⟩ := run_bind_ok ran
  have v2 : Trace.calmView c2 = Trace.calmView ctx := (Trace.Calm.pathAllocation got2).trans v1
  extract_lets -underBinder jpB at ran
  have ran : ∃ c3, Trace.calmView c3 = Trace.calmView ctx ∧ (jpB ()).run c3 = .ok (out, last) := by
    split at ran
    · obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
      exact ⟨c3, (Trace.Calm.checkUserString _ _ checked).trans v2, ran⟩
    · exact ⟨c2, v2, ran⟩
  obtain ⟨c3, v3, ran⟩ := ran
  have k3 : c3.kernel = ctx.kernel := congrArg Prod.fst v3
  have e3 : c3.events = ctx.events := congrArg Prod.snd v3
  try simp -zeta only [jpB] at ran
  -- the kernel, the space and the path
  have ran := run_get_bind ran
  obtain ⟨space, c4, got4, ran⟩ := run_bind_ok ran
  obtain ⟨eq4, isSpace⟩ := run_getAddressSpace got4
  subst c4
  split at ran
  · dead
  rename_i path copied
  obtain ⟨_, c5, pure5, ran⟩ := run_bind_ok ran
  cases pure5
  -- the flag is cleared
  extract_lets -underBinder jpC at ran
  have ran : ∃ c6, (c6.kernel = ctx.kernel ∨ c6.kernel = ctx.kernel.setTask tid (limitCleared task)) ∧
      c6.events = ctx.events ∧ c6.kernel.current = some tid ∧
      c6.kernel.task? tid = some (limitCleared task) ∧
      c6.kernel.setTask tid (Rseq.scheduleRefresh (limitCleared task)) =
        ctx.kernel.setTask tid (Rseq.scheduleRefresh (limitCleared task)) ∧
      (jpC ()).run c6 = .ok (out, last) := by
    split at ran
    · obtain ⟨_, c6, mod, ran⟩ := run_bind_ok ran
      obtain ⟨tid', t', cur', found', kernel6, events6⟩ := run_modifyCurrentTask mod
      rw [k3] at cur' found'
      have eqI : tid' = tid := Option.some.inj (cur'.symm.trans current)
      subst tid'
      have eqT' : t' = task := Option.some.inj (found'.symm.trans found)
      subst t'
      have kernel6' : c6.kernel = ctx.kernel.setTask tid (limitCleared task) := by
        rw [kernel6, k3]; rfl
      refine ⟨c6, .inr kernel6', events6.trans e3, ?_, ?_, ?_, ran⟩
      · rw [kernel6']; exact current
      · rw [kernel6', task?_setTask, if_pos rfl]
      · rw [kernel6', setTask_setTask_of_present found]
    · rename_i notPossible
      have same : limitCleared task = task :=
        limitCleared_of_ne (fun h => notPossible (by rw [h]; decide))
      refine ⟨c3, .inl k3, e3, by rw [k3]; exact current, by rw [k3, same]; exact found,
        by rw [k3], ran⟩
  obtain ⟨c6, kernel6, events6, current6, found6, refreshed6, ran⟩ := ran
  try simp -zeta only [jpC] at ran
  -- the executable
  obtain ⟨opened?, c7, got7, ran⟩ := run_bind_ok ran
  have v7 : Trace.calmView c7 = Trace.calmView c6 := Trace.calm_openExecutable path none got7
  have k7 : c7.kernel = c6.kernel := congrArg Prod.fst v7
  rcases opened? with failure | file
  · dead
  dsimp -zeta only at ran
  obtain ⟨_, c8, pure8, ran⟩ := run_bind_ok ran
  cases pure8
  -- the caller, its process, the configuration and the stack limit
  obtain ⟨caller, c9, got9, ran⟩ := run_bind_ok ran
  obtain ⟨eq9, cur9⟩ := run_getCurrentTask got9
  subst c9
  have task7 : c7.kernel.currentTask? = some (limitCleared task) := by
    simp only [KernelData.currentTask?, k7, current6, Option.bind_some, found6]
  obtain rfl : caller = limitCleared task := Option.some.inj (cur9.symm.trans task7)
  obtain ⟨process, c10, got10, ran⟩ := run_bind_ok ran
  obtain ⟨eq10, isProcess⟩ := run_getProcess got10
  subst c10
  obtain ⟨configuration, c11, got11, ran⟩ := run_bind_ok ran
  obtain ⟨conf, eq11⟩ := run_require got11
  subst c11
  obtain ⟨stackLimit, c12, got12, ran⟩ := run_bind_ok ran
  obtain ⟨limit, eq12⟩ := run_require got12
  subst c12
  -- the strings
  obtain ⟨copiedInput, c13, got13, ran⟩ := run_bind_ok ran
  have v13 : Trace.calmView c13 = Trace.calmView c7 := Trace.calm_input _ _ _ _ _ got13
  rcases copiedInput with error | input
  · dead
  dsimp -zeta only at ran
  obtain ⟨_, c14, pure14, ran⟩ := run_bind_ok ran
  cases pure14
  -- the rseq refresh
  obtain ⟨_, c15, mod15, ran⟩ := run_bind_ok ran
  obtain ⟨tid', t', cur', found', kernel15, events15⟩ := run_modifyCurrentTask mod15
  have k13 : c13.kernel = c6.kernel := (congrArg Prod.fst v13).trans k7
  rw [k13] at cur' found'
  have eqI : tid' = tid := Option.some.inj (cur'.symm.trans current6)
  subst tid'
  have eqT' : t' = limitCleared task := Option.some.inj (found'.symm.trans found6)
  subst t'
  have kernel15' : c15.kernel = ctx.kernel.setTask tid (Rseq.scheduleRefresh (limitCleared task)) := by
    rw [kernel15, k13, refreshed6]
  have events15' : c15.events = ctx.events := by
    rw [events15, show c13.events = c7.events from congrArg Prod.snd v13,
      show c7.events = c6.events from congrArg Prod.snd v7, events6]
  -- the set-ID, capability and binfmt_misc checks
  extract_lets -underBinder jpD at ran
  split at ran
  · dead
  try simp -zeta only [jpD] at ran
  obtain ⟨_, c16, caps, ran⟩ := run_bind_ok ran
  have v16 : Trace.calmView c16 = Trace.calmView c15 :=
    Trace.Calm.discard (Trace.Calm.requireThat _ _ _) caps
  extract_lets -underBinder jpE at ran
  split at ran
  · dead
  try simp -zeta only [jpE] at ran
  -- the file's contents and the decoded executable
  split at ran
  case h_2 => dead
  rename_i contents gotContents
  split at ran
  · dead
  rename_i executable readExe
  obtain ⟨_, c17, pure17, ran⟩ := run_bind_ok ran
  cases pure17
  obtain ⟨enoexec, c18, got18, ran⟩ := run_bind_ok ran
  have v18 : Trace.calmView c18 = Trace.calmView c15 :=
    (Trace.Calm.readIfNext _ got18).trans v16
  split at ran
  · dead
  -- the interpreter
  extract_lets -underBinder interp0 jpF at ran
  have rest : ∀ (interp : Option Loader.Interpreter) (c : Context),
      Trace.calmView c = Trace.calmView c15 →
      (executable.interpreterHeader.isSome = false → interp = none) →
      (jpF () interp).run c = .ok (out, last) → Values raw ctx tid task out last := by
    intro interp c view noInterp ran
    try simp -zeta only [jpF] at ran
    extract_lets -underBinder jpG at ran
    split at ran
    · dead
    try simp -zeta only [jpG] at ran
    obtain ⟨choice, c19, got19, ran⟩ := run_bind_ok ran
    have possible := choice_possible got19
    have v19 : Trace.calmView c19 = Trace.calmView c15 := (Trace.Calm.choice _ got19).trans view
    extract_lets -underBinder layout jpH at ran
    split at ran
    · dead
    try simp -zeta only [jpH] at ran
    extract_lets -underBinder jpW at ran
    have tail : ∀ (work : PendingExec) (c' : Context), Trace.calmView c' = Trace.calmView c15 →
        (jpW work).run c' = .ok (out, last) → (Execve.complete work).run c' = .ok (out, last) := by
      intro work c' view' ran
      try simp -zeta only [jpW] at ran
      obtain ⟨callerId, c20, got20, ran⟩ := run_bind_ok ran
      obtain ⟨eq20, cur20⟩ := run_getCurrent got20
      subst c20
      have kc : c'.kernel = c15.kernel := congrArg Prod.fst view'
      have eqC : callerId = tid := by
        rw [kc, kernel15'] at cur20
        exact Option.some.inj (cur20.symm.trans current)
      subst callerId
      extract_lets -underBinder jpX at ran
      split at ran
      · dead
      try simp -zeta only [jpX] at ran
      extract_lets -underBinder peers jpY at ran
      split at ran
      · dead
      try simp -zeta only [jpY] at ran
      split at ran
      · exact ran
      · rename_i notEmpty
        exact (notEmpty (by simp only [peers]; rw [k3]; exact alone)).elim
    have facts : ∀ (work : PendingExec), (Execve.complete work).run c19 = .ok (out, last) →
        ((work = .install file.file executable input choice
            (Loader.layout executable input (launchFor c3.kernel configuration (limitCleared task) process)
              choice) stackLimit interp ∧
          (Loader.layout executable input (launchFor c3.kernel configuration (limitCleared task) process)
              choice).failure executable input
            (launchFor c3.kernel configuration (limitCleared task) process) choice interp = none) ∨
          work = .killed file.file (interp.map (·.file))) → Values raw ctx tid task out last := by
      intro work done shape
      rw [k3] at isSpace copied conf limit got13 gotContents readExe shape
      refine ⟨allocation, space, path, c6, c7, file, process, configuration, stackLimit, c7, c13,
        input, contents, executable, interp, choice, work, c19, isSpace, copied, kernel6, got7, k7,
        ?_, conf, limit, k7, got13, gotContents, readExe, noInterp, possible, shape, ?_, ?_, done⟩
      · rcases kernel6 with k6 | k6
        · rw [← k6, ← k7]; exact isProcess
        · rw [← cleared_currentProcess current found, ← k6, ← k7]; exact isProcess
      · rw [show c19.kernel = c15.kernel from congrArg Prod.fst v19, kernel15']
      · rw [show c19.events = c15.events from congrArg Prod.snd v19, events15']
    split at ran
    · rename_i accepted
      obtain ⟨_, c21, pure21, ran⟩ := run_bind_ok ran
      cases pure21
      exact facts _ (tail _ c19 v19 ran) (.inl ⟨rfl, accepted⟩)
    · obtain ⟨_, c21, pure21, ran⟩ := run_bind_ok ran
      cases pure21
      exact facts _ (tail _ c19 v19 ran) (.inr rfl)
    · dead
  -- the interpreter's open, when the executable names one
  split at ran
  · rename_i hasHeader
    have noInterp : executable.interpreterHeader.isSome = false → False := by
      intro h; rw [h] at hasHeader; cases hasHeader
    split at ran
    · dead
    split at ran
    · dead
    obtain ⟨_, c22, pure22, ran⟩ := run_bind_ok ran
    cases pure22
    split at ran
    · obtain ⟨chosen, c23, got23, ran⟩ := run_bind_ok ran
      have v23 : Trace.calmView c23 = Trace.calmView c15 :=
        (Trace.Calm.interpreterOpenFailure got23).trans v18
      obtain ⟨openedI, c24, got24, ran⟩ := run_bind_ok ran
      have v24 : Trace.calmView c24 = Trace.calmView c15 :=
        (Trace.calm_openExecutable _ _ got24).trans v23
      rcases openedI with failure | foundI
      · dead
      dsimp -zeta only at ran
      obtain ⟨_, c25, pure25, ran⟩ := run_bind_ok ran
      cases pure25
      split at ran
      · extract_lets -underBinder jpR at ran
        split at ran
        · dead
        try simp -zeta only [jpR] at ran
        dead
      · dead
      · split at ran
        · dead
        exact rest _ c24 v24 (fun h => (noInterp h).elim) ran
    · exact rest _ c18 v18 (fun h => (noInterp h).elim) ran
  · rename_i noHeader
    exact rest _ c18 v18 (fun _ => rfl) ran

end ProvableZdr.Gate.LinuxLemmas.Execve.Values
