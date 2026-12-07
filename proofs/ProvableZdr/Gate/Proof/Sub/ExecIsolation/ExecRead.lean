import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecComplete

/-!
# What a committed `execve` read and installed

`exec_read` joins the walk of `Execve.execute` (`execute_values`) and of the commit
(`complete_values`) under the dispatch of call 59: stack-growth retries and the driver release.
Its result is a record `ExecRead` of every value of the committing run, from the path it copied
to the kernel `built` whose release of the caller's old resources is the handler's result.

A property of the kernel at the committing run (after any stack growth) is taken as a predicate
`S` that the caller shows stable under the retries of this call.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs Procs
  Procs.ExecCall

private theorem spaceCompare (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]

local instance : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_swap := by intros; simp only [spaceCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [spaceCompare] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

/-- The values of the run of `execve` that commits. -/
structure ExecRead where
  /-- The kernel of the committing run: the source kernel after any stack growth. -/
  kernel : KernelData
  /-- The caller. -/
  task : Task
  allocation : Files.CopyPathAllocation
  space : AddressSpace
  path : List UInt8
  /-- The states around the lookup of the path. -/
  opening : Context
  opened : Context
  file : Files.StatResult.FoundFile
  process : Process
  configuration : Loader.Configuration
  stackLimit : ResourceLimit
  /-- The states around the copy of the argument and environment strings. -/
  copying : Context
  copiedTo : Context
  input : Loader.Input
  contents : FileContents
  executable : Loader.Executable
  /-- The ELF interpreter the executable names, opened and decoded (`none` for a static file). -/
  interpreter : Option Loader.Interpreter
  choice : Loader.Choice
  /-- The kernel after the caller's cleanup, and with the new image in place. -/
  mid : KernelData
  built : KernelData
  fresh : Task
  proc : Process
  group : Process
  events : List Event

namespace ExecRead

/-- The caller's row once `execve` cleared its RLIMIT_NPROC flag. -/
abbrev cleared (v : ExecRead) : Task := LinuxLemmas.Execve.limitCleared v.task

/-- The launch record of the call. -/
def launch (v : ExecRead) : Loader.Launch := execLaunch v.kernel v.configuration v.cleared v.process

def layout (v : ExecRead) : Loader.Layout := Loader.layout v.executable v.input v.launch v.choice

/-- The image the commit installs, built over the backing store the cleanup left. -/
def image (v : ExecRead) :=
  v.layout.image v.executable v.input v.choice v.mid.backing (some v.file.file) v.interpreter

/-- The record is the one of the call `raw` of `tid` that starts at `ip`/`sp` and leaves `u`. -/
structure Holds (v : ExecRead) (raw : RawArguments) (tid : Tid) (ip sp : Nat) (u : KernelData) :
    Prop where
  current : v.kernel.current = some tid
  found : v.kernel.task? tid = some v.task
  space : v.kernel.currentSpace? = some v.space
  copied : Files.copyPath v.space v.kernel.backing raw.arg1.toNat v.allocation = .copied v.path
  opening : v.opening.kernel = v.kernel ∨ v.opening.kernel = v.kernel.setTask tid v.cleared
  opened : (ExceptT.run (execOpen v.path)).run v.opening = .ok (.ok v.file, v.opened)
  process : v.kernel.currentProcess? = some v.process
  configuration : v.kernel.hostFacts.settings.configuration.toOption = some v.configuration
  stackLimit : v.launch.keptStackLimit.toOption = some v.stackLimit
  copying : v.copying.kernel = v.opening.kernel
  input : (ExceptT.run (execInput v.path raw.arg2.toNat raw.arg3.toNat v.launch.stackLimit
    (Loader.argumentCopyMayFail v.launch))).run v.copying = .ok (.ok v.input, v.copiedTo)
  contents : v.kernel.fileSystem.contents.get? v.file.file = some v.contents
  executable : Loader.readExecutableFile v.contents v.kernel.backing = .ok v.executable
  noInterpreter : v.executable.interpreterHeader.isSome = false → v.interpreter = none
  possible : v.choice.Possible v.executable
  accepted : v.layout.failure v.executable v.input v.launch v.choice v.interpreter = none
  entry : ip = Loader.entryPoint v.executable v.choice v.interpreter
  stack : sp = v.layout.stackPointer
  midCurrent : v.mid.current = some tid
  midTask : v.mid.task? tid = some (execClean (Rseq.scheduleRefresh v.cleared))
  midProcess : v.mid.process? v.task.process = some v.proc
  midProcesses : v.mid.processes = ((v.kernel.setTask tid (Rseq.scheduleRefresh v.cleared)).modifyProcess
    v.task.process fun p => { p with exitedLeader := none, signalTarget := none }).processes
  midFiles : v.mid.fileSystem = v.kernel.fileSystem
  midHost : v.mid.hostFacts = v.kernel.hostFacts
  /-- The cleanup only raises the page allocation bound. -/
  midPages : v.kernel.backing.nextPage ≤ v.mid.backing.nextPage
  tasks : v.built.tasks = v.mid.tasks.insert tid v.fresh
  spaces : v.built.spaces = v.mid.spaces.insert v.fresh.space v.image.space
  backing : v.built.backing = v.image.backing
  processes : v.built.processes = v.mid.processes.insert v.task.process v.group
  limits : v.group.limits = v.proc.limits.insert RLIMIT_STACK v.stackLimit
  builtCurrent : v.built.current = v.mid.current
  builtFiles : v.built.fileSystem = v.mid.fileSystem
  /-- The cleanup and the installation keep the pipes and the open descriptions, and the
  installation adds one descriptor table, under a new identifier. -/
  midPipes : v.mid.pipes = v.kernel.pipes
  midOpen : v.mid.openFiles = v.kernel.openFiles
  midTables : v.mid.fileTables = v.kernel.fileTables
  builtPipes : v.built.pipes = v.mid.pipes
  builtOpen : v.built.openFiles = v.mid.openFiles
  builtTables : ∃ table, v.built.fileTables = v.mid.fileTables.insert v.fresh.fileTable table
  freshTable : v.fresh.fileTable.val = 1 + v.mid.fileTables.foldl (fun n id _ => max n id.val) 0
  fresh : v.fresh = { execClean (Rseq.scheduleRefresh v.cleared) with
    space := v.fresh.space, fileTable := v.fresh.fileTable, phase := .user
    credentials := { v.task.credentials with
      suid := v.task.credentials.euid, sgid := some v.task.credentials.egid,
      fsuid := v.task.credentials.euid, fsgid := v.task.credentials.egid,
      capabilities := .empty, permittedCapabilities := .empty, keepCaps := false,
      processLimitFlag := .clear }
    name := Loader.execName v.input.execfn
    signalStack := { flags := v.task.signalStack.flags }, shstkFeaturesLocked := 0 }
  free : VM.NoKvm v.built
  sockets : OnlyVsockSockets v.built
  released : v.built.releaseDepartedE [Rseq.scheduleRefresh v.cleared] = .ok (u, v.events)

/-- The lookup ran on the file system of the committing run's kernel: clearing the caller's
RLIMIT_NPROC flag only edits its row. -/
theorem Holds.openingFiles {v : ExecRead} {raw tid ip sp u} (h : v.Holds raw tid ip sp u) :
    v.opening.kernel.fileSystem = v.kernel.fileSystem := by
  rcases h.opening with e | e <;> rw [e] <;> rfl

/-- After the release the caller is the new task, in the address space of the image. -/
theorem Holds.installed {v : ExecRead} {raw tid ip sp u} (h : v.Holds raw tid ip sp u) :
    u.task? tid = some v.fresh ∧ u.space? v.fresh.space = some v.image.space := by
  have rel := KernelFrame.release_spaces h.free h.sockets h.released
  have here : v.built.task? tid = some v.fresh := by
    simp only [KernelData.task?, h.tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
      tid_compare_eq, ite_true]
  have live : v.fresh.holdsResources = true := by rw [h.fresh]; rfl
  refine ⟨by simpa only [KernelData.task?, rel.tasks] using here, ?_⟩
  rw [rel.held tid v.fresh here live]
  simp only [KernelData.space?, h.spaces, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert_self]

/-- The executable of the caller's address space after the commit is the file the lookup found. -/
theorem Holds.executable_file {v : ExecRead} {raw tid ip sp u} (h : v.Holds raw tid ip sp u) :
    ∃ t, u.task? tid = some t ∧ (u.space? t.space).bind (·.executable) = some v.file.file := by
  obtain ⟨task, space⟩ := h.installed
  exact ⟨v.fresh, task, by rw [space]; rfl⟩

end ExecRead

/-- An outcome that starts a new program passes the driver release unchanged. -/
theorem driver_executes {op : SysM Outcome} {ctx last : Context} {ip sp : Nat}
    (ran : (withDriverReleaseOnReturn op).run ctx = .ok (.executes ip sp, last)) :
    op.run ctx = .ok (.executes ip sp, last) := by
  unfold withDriverReleaseOnReturn at ran
  obtain ⟨out, mid, step, tail⟩ := run_bind_ok ran
  cases out with
  | returns v =>
    obtain ⟨task, c1, got, after⟩ := run_bind_ok (a := getCurrentTask)
      (f := fun t => Driver.releaseUnheld t.space >>= fun _ => pure (Outcome.returns v)) tail
    obtain ⟨_, c2, sweep, finish⟩ := run_bind_ok (a := Driver.releaseUnheld task.space)
      (f := fun _ => pure (Outcome.returns v)) after
    cases finish
  | executes ip' sp' => cases tail; exact step
  | exits => cases tail
  | blocked => cases tail
  | restores c f => cases tail

set_option maxHeartbeats 1600000 in
/-- The committing run of call 59, with all its values. `S` is any property of the source kernel
that the retries of this call keep. -/
theorem exec_read {s : KernelState} {tid : Tid} {r : Syscalls.Result} {answers} {ip sp : Nat}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .executes ip sp)
    {S : KernelData → Prop} (start : S s.external)
    (grow : ∀ {c : Context} {id start count rem stack}, S c.kernel →
      (Execve.execute (Engine.syscallArguments call.entry.context)).run c =
        .error (.input (.grewStack id start count rem)) →
      c.kernel.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack →
      S (StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind)) :
    ∃ v : ExecRead, S v.kernel ∧ v.task = call.task ∧
      v.Holds (Engine.syscallArguments call.entry.context) tid ip sp r.kernel := by
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨cur, found, ph⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found ph
    have listed := regs.1.allowed
    rw [nr] at listed; exact absurd listed (by decide)
  rw [nr] at ran
  unfold Syscalls.execute at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at ran
  obtain ⟨last, run, eq⟩ := runOutcome_ok ran
  rw [out] at run
  have run := driver_executes run
  rw [eq]
  refine KernelFrame.stack_retries_with
    (S := fun k => S k ∧ HandlerState child k ∧ OnlyVsockSockets k ∧ k.current = some tid ∧
      k.task? tid = some call.task)
    (Q := fun o u => o = .executes ip sp → ∃ v : ExecRead, S v.kernel ∧ v.task = call.task ∧
      v.Holds (Engine.syscallArguments call.entry.context) tid ip sp u)
    ⟨start, .of_machine mi facts, mi.sockets, cur, found⟩ ?_ ?_ run rfl
  · intro c id start count rem stack held failed boundary
    refine ⟨grow held.1 failed boundary, held.2.1.grow .., ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2.2
  · intro c u value held one isExec
    subst isExec
    obtain ⟨hS, h, net, current, row⟩ := held
    have alone : ((c.kernel.threadsInOrder call.task.process).filter
        (fun x => x.1 != tid)).isEmpty = true := by
      rw [ExitGroupCall.members h.facts.leaders row]; simp
    obtain ⟨allocation, space, path, c3, c5, file, process, configuration, stackLimit, c8, c11,
      input, contents, executable, interpreter, choice, work, c', isSpace, copied, k3, ranOpen, _,
      isProcess, conf, limit, k8, ranInput, gotContents, readExe, noInterp, possible, shape, atEnd, _,
      done⟩ := execute_values current row alone one
    have h1 : HandlerState child c'.kernel := by
      rw [atEnd]
      exact h.setTask row _ (by
        obtain ⟨_, flag⟩ := row_rseq h.facts.tasks row
        unfold rowView Rseq.scheduleRefresh LinuxLemmas.Execve.limitCleared
        simp only [flag]; cases call.task.rseq <;> rfl) rfl rfl
    have row1 : c'.kernel.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)) := by
      rw [atEnd]; simp only [task?_setTask, ite_true]
    obtain ⟨file', executable', input', choice', layout', stackLimit', interpreter', mid, built, fresh, proc,
      group, es, isWork, ipEq, spEq, midCur, midTask, midProc, midProcs, midFs, midHost, midPages, tasks,
      spaces, backing, procs, limits, bCur, bFs, mPipes, mOpen, mTables, bPipes, bOpen, bTables,
      above, freshEq, hBuilt, netBuilt, released⟩ :=
      complete_values h1 (by rw [atEnd]; exact fun id sock hit => net id sock hit)
        (by rw [atEnd]; exact current) row1 ph off done
    rcases shape with ⟨rfl, accepted⟩ | rfl
    · cases isWork
      refine ⟨⟨c.kernel, call.task, allocation, space, path, c3, c5, file, process, configuration,
        stackLimit, c8, c11, input, contents, executable, interpreter, choice, mid, built, fresh, proc,
        group, es⟩,
        hS, rfl, ?_⟩
      exact
        { current := current, found := row, space := isSpace, copied := copied, opening := k3,
          opened := ranOpen, process := isProcess, configuration := conf, stackLimit := limit,
          copying := k8, input := ranInput, contents := gotContents, executable := readExe,
          noInterpreter := noInterp, possible := possible, accepted := accepted, entry := ipEq, stack := spEq,
          midCurrent := midCur, midTask := midTask, midProcess := midProc,
          midProcesses := by rw [← atEnd]; exact midProcs,
          midFiles := midFs.trans (by rw [atEnd]; rfl),
          midHost := midHost.trans (by rw [atEnd]; rfl),
          midPages := by rw [atEnd] at midPages; exact midPages,
          tasks := tasks, spaces := spaces, backing := backing, processes := procs, limits := limits,
          builtCurrent := bCur, builtFiles := bFs,
          midPipes := mPipes.trans (by rw [atEnd]; rfl),
          midOpen := mOpen.trans (by rw [atEnd]; rfl),
          midTables := mTables.trans (by rw [atEnd]; rfl),
          builtPipes := bPipes, builtOpen := bOpen, builtTables := bTables, freshTable := above,
          fresh := freshEq, free := hBuilt.noKvm,
          sockets := netBuilt, released := released }
    · cases isWork

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
