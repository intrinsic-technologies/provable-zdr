import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRobustReplies
import ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials

/-! The standalone inputs of lean-x86 `capMmapFloor`: along an admitted standalone prefix
that has not published its exit, the engine task holds no `CAP_SYS_RAWIO`, and the kernel keeps
the launch's `vm.mmap_min_addr` (4096).

Only the loader writes `hostFacts`, and no allowed engine number writes credentials. The walk
below is the walk of `soloRobustAtPrefix` (`Src.SoloRobust`). It carries `SoloCap` next to
`SoloFacts`, through the same raw handlers (`Src.SoloRobustRaw`), exit paths
(`Src.SoloRobustExit`), transfers (`Src.SoloRobustIO`) and completion (`Src.SoloRobustReplies`).
`SoloCap` holds only while the task is present, so the notify stage, which retires the last
task, keeps it trivially. The launch fact is `rfl` on `Llama2c.deployment` (`rawio := false`, no
inherited capabilities). -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- While the standalone task is present, its credentials lack `CAP_SYS_RAWIO`, and the kernel
keeps the host facts `H`. -/
def SoloCap (tid : Tid) (H : KernelData.HostFacts) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → k.hostFacts = H ∧ t.credentials.capabilities.sysRawio = false

/-- A launch with `rawio := false` and no inherited capabilities gives no `CAP_SYS_RAWIO`. -/
theorem launch_sysRawio {launch : Loader.Launch} (off : launch.rawio = false)
    (empty : launch.inherited.capabilities = .empty) : launch.credentials.capabilities.sysRawio = false := by
  first
    | (simp only [Loader.Launch.credentials,off,empty]; decide)
    | (unfold Loader.Launch.credentials; dsimp only; rw [off,empty]; decide)
    | (simp [Loader.Launch.credentials,off,empty,Capabilities.set,Capabilities.sysRawio,Capabilities.has,
        Capabilities.empty,Capabilities.ofMask])

/-! ## Frame lemmas -/

/-- Copy of `Sub.KfFields.HostSettings.of_stored`. -/
private theorem capStoredHost {k u : KernelData} (f : KernelFrame.Stored k u) : u.hostFacts = k.hostFacts :=
  show (KernelFrame.storage u).hostFacts = (KernelFrame.storage k).hostFacts from
    congrArg KernelData.hostFacts f.fields

/-- Copy of `Sub.KfFields.HostSettings.runHost`. -/
private theorem capRunHost {k u : KernelData} (f : KernelFrame.RunEdits k u) : u.hostFacts = k.hostFacts := by
  induction f with
  | generated frame =>
    obtain ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ := frame.changes <;> rw [eq] <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | groupExit => exact capStoredHost (KernelFrame.Stored.groupExit ..)
  | trans _ _ a b => exact b.trans a

namespace SoloCap

/-- A step that keeps the task's credentials and the host facts. -/
theorem of_kept {tid H} {k u : KernelData} (old : SoloCap tid H k)
    (kept : Sub.KfFields.Pid1Credentials.KeptAt tid k u) (host : u.hostFacts = k.hostFacts) :
    SoloCap tid H u := by
  intro t row
  have hit : (k.task? tid).map Task.credentials = some t.credentials :=
    Eq.trans (Eq.symm kept) (by rw [row]; try rfl)
  obtain ⟨t0,before,creds⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨same,raw⟩ := old t0 before
  exact ⟨host.trans same,by rw [← creds]; exact raw⟩

theorem of_tables {tid H} {k u : KernelData} (old : SoloCap tid H k) (tasks : u.tasks = k.tasks := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl) : SoloCap tid H u := by
  have task : u.task? tid = k.task? tid := by simp only [KernelData.task?,tasks]
  exact old.of_kept (by unfold Sub.KfFields.Pid1Credentials.KeptAt; rw [task]) host

theorem quiet {tid H} {k u : KernelData} (old : SoloCap tid H k) (q : Quiet k u) : SoloCap tid H u :=
  old.of_tables q.tasks q.host

theorem memory {tid H} {k u : KernelData} (old : SoloCap tid H k) (m : Procs.MemoryFrame k u) :
    SoloCap tid H u := by
  cases m
  exact old.of_tables

theorem current {tid H} {k : KernelData} (old : SoloCap tid H k) (sel : Option Tid) :
    SoloCap tid H {k with current := sel} := old.of_tables

/-- Replace a row by one with the same credentials. -/
theorem set {tid H} {k : KernelData} {id t} (old : SoloCap tid H k) (row : k.task? id = some t) (v : Task)
    (creds : v.credentials = t.credentials) : SoloCap tid H (k.setTask id v) :=
  old.of_kept (Sub.KfFields.Pid1Credentials.setAt tid row creds) rfl

theorem modify {tid H} {k : KernelData} (old : SoloCap tid H k) (id : Tid) (f : Task → Task)
    (creds : ∀ t, (f t).credentials = t.credentials) : SoloCap tid H (k.modifyTask id f) :=
  old.of_kept (Sub.KfFields.Pid1Credentials.modifiedAt tid k id f creds) rfl

/-- Stage exit work, deselecting the task. -/
theorem exitWork {tid H} {k : KernelData} (old : SoloCap tid H k) (id : Tid) (w : Task.ExitWork) :
    SoloCap tid H {k.modifyTask id (fun t => {t with phase := .exiting w}) with current := none} :=
  (old.modify id (fun t => {t with phase := .exiting w}) (fun _ => rfl)).of_tables

theorem empty {tid H} {k : KernelData} (gone : k.tasks.isEmpty = true) : SoloCap tid H k := by
  have absent : k.task? tid = none := Std.TreeMap.getElem?_of_isEmpty gone
  intro t row
  simp [absent] at row

/-- Group staging keeps every credential and the host facts. -/
theorem staged {tid H} {k : KernelData} (old : SoloCap tid H k) (pid proc status members) :
    SoloCap tid H (VM.startGroupExitMembers k pid proc status members) :=
  old.of_kept (Sub.KfFields.Pid1Credentials.groupExit k pid proc status members tid)
    (capStoredHost (KernelFrame.Stored.groupExit k pid proc status members))

theorem edits {tid H} {k u : KernelData} (old : SoloCap tid H k) (change : KernelFrame.RunEdits k u) :
    SoloCap tid H u :=
  old.of_kept (Sub.KfFields.Pid1Credentials.runAt tid change) (capRunHost change)

theorem reap {tid H} {k : KernelData} (old : SoloCap tid H k) (pid : ProcessId) :
    SoloCap tid H (k.reapProcess pid) := by
  intro t row
  change (k.reapProcess pid).tasks[tid]? = some t at row
  simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map] at row
  obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
  obtain ⟨same,raw⟩ := old before found
  refine ⟨same,?_⟩
  split <;> (try split) <;> exact raw

theorem network {tid H} {s u id event log} (old : SoloCap tid H s.external)
    (step : Engine.step P s (.network id event) = .next u log) : SoloCap tid H u.external := by
  have view := EngineProjection.network_view step
  have tasks := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view
  have host := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.hostFacts) view
  change u.external.tasks = s.external.tasks at tasks
  change u.external.hostFacts = s.external.hostFacts at host
  exact old.of_tables tasks host

theorem trigger {tid H} {s u id ans log} (old : SoloCap tid H s.external)
    (step : Engine.step P s (.trigger id ans) = .next u log) : SoloCap tid H u.external := by
  rcases VM.engine_trigger_every P s id ans with rejected | ⟨_,_,_,_,_,_,_,accepted,_⟩
  · rw [step] at rejected; contradiction
  · obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans accepted)
    exact old.of_tables

theorem reapStep {tid H} {s u pid log} (old : SoloCap tid H s.external)
    (step : Engine.step P s (.reapExternal pid) = .next u log) : SoloCap tid H u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next reaped
  cases step
  unfold KernelData.reapExternal at reaped
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reaped
  obtain ⟨_,_,_,_,rfl⟩ := reaped
  exact old.reap pid

/-- The cleanup stage of an exit-stage reply. -/
theorem cleanup {tid H} {k : KernelData} {who task work answers cpu r} (old : SoloCap tid H k)
    (cur : k.current = some who) (row : k.task? who = some task) (waits : GateWaits k)
    (stage : work.stage = .cleanup) (ran : runOutcome k answers (advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ SoloCap tid H r.kernel := by
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold advanceExit at body
  apply KernelFrame.stack_retries (Q := fun out u => out = .exits ∧ SoloCap tid H u) _ body
  intro c next out growth ok
  have quiet := growth.quiet
  have grown : SoloCap tid H c.kernel := old.quiet quiet
  obtain ⟨status,v,w,frame,_,same⟩ := cleanupRaw (quiet.current.trans cur)
    (by simpa only [KernelData.task?,quiet.tasks] using row) (waits.of_tasks quiet.tasks) stage ok
  refine ⟨status,?_⟩
  rw [same]
  exact (grown.memory frame).exitWork who w

/-- The release stage of an exit-stage reply. -/
theorem release {tid H} {k : KernelData} {who task work answers cpu r} (old : SoloCap tid H k)
    (cur : k.current = some who) (row : k.task? who = some task) (one : k.tasks.toList = [(who,task)])
    (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (wait : work.wait = none) (files : VM.TerminalFilesQuiet k task.fileTable)
    (ran : runOutcome k answers (advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ SoloCap tid H r.kernel := by
  obtain ⟨out,next⟩ := soloRelease cur row one phase stage wait files ran
  refine ⟨out,?_⟩
  rw [next]
  exact old.exitWork who {work with stage := .notify}

/-- The loaded standalone task has the launch's credentials. -/
theorem atLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports)
    (off : launch.credentials.capabilities.sysRawio = false) :
    SoloCap tid loaded.external.hostFacts loaded.external := by
  intro t row
  refine ⟨rfl,?_⟩
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  -- lean-x86: `load_eq_build` names the interpreter the loader opened.
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq] at row
  change (({current := some tid} : KernelData).setTask tid _).task? tid = some t at row
  simp only [task?_setTask,ite_true,Option.some.injEq] at row
  subst t
  exact off

theorem changeTask {tid H} (f : Task → Task) (creds : ∀ t, (f t).credentials = t.credentials) :
    Files.WriteActions.KernelKeeps (SoloCap tid H) (modifyCurrentTask f) := by
  intro ctx last v h actual
  obtain ⟨id,t,_,row,updated⟩ := run_modifyCurrentTask actual
  rw [updated]
  exact h.set row (f t) (creds t)

theorem block {tid H} (w : Wait) : Files.WriteActions.KernelKeeps (SoloCap tid H) (Syscalls.block w) := by
  intro c last out held ran
  obtain ⟨_,id,t,e,_,row,phase,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact held.set row _ rfl

end SoloCap

/-! ## The returning raw handlers -/

/-- The raw-handler facts `SoloRaw`, with `SoloCap`. -/
abbrev RawCap (tid : Tid) (H : KernelData.HostFacts) (k : KernelData) := SoloRaw tid k ∧ SoloCap tid H k

namespace RawCap

theorem quiet {tid H k u} (h : RawCap tid H k) (q : Quiet k u) : RawCap tid H u := ⟨h.1.quiet q,h.2.quiet q⟩

theorem memory {tid H k u} (h : RawCap tid H k) (m : Procs.MemoryFrame k u) : RawCap tid H u :=
  ⟨h.1.memory m,h.2.memory m⟩

theorem current {tid H k} (h : RawCap tid H k) (sel : Option Tid) : RawCap tid H {k with current := sel} :=
  ⟨⟨⟨⟨h.1.1.1.owner,h.1.1.1.group⟩,h.1.1.2.1,h.1.1.2.2⟩,h.1.2⟩,h.2.current sel⟩

theorem changeTask {tid H} (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (phase : ∀ t, (f t).phase = t.phase)
    (table : ∀ t, (f t).fileTable = t.fileTable) (creds : ∀ t, (f t).credentials = t.credentials) :
    Files.WriteActions.KernelKeeps (RawCap tid H) (modifyCurrentTask f) :=
  fun h ran => ⟨SoloRaw.changeTask f proc phase table h.1 ran,SoloCap.changeTask f creds h.2 ran⟩

theorem returning {tid H k nr raw answers cpu result} {body : RawArguments → SysM (BitVec 64)}
    (h : RawCap tid H k) (which : catalog.lookup nr = some (Handler.returning body))
    (keep : Files.WriteActions.KernelKeeps (RawCap tid H) (body raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    RawCap tid H result.kernel ∧ ∃ v, result.outcome = .returns v := by
  apply Walk.dispatch_rel (R := RawCap tid H) (post := fun out => ∃ v, out = .returns v) which _ RawCap.quiet ran
  intro last out hit
  unfold Handler.returning at hit
  rw [StateT.run_map] at hit
  cases inner : (body raw).run {kernel := k, answers, cpu} with
  | error err => rw [inner] at hit; cases hit
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [inner] at hit
    cases hit
    exact ⟨keep h inner,v,rfl⟩

end RawCap

set_option maxHeartbeats 800000 in
/-- Memory, offset and clear-child-TID calls keep the credentials. -/
theorem soloBasicCap {tid H k nr raw ans cpu r} (h : RawCap tid H k)
    (number : nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) :
    RawCap tid H r.kernel ∧ ∃ v, r.outcome = .returns v := by
  rcases number with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.returning (body := fun a => LinuxUser.Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Procs.Seek.body_preserves (fun h hit _ => RawCap.quiet h (Quiet.openFiles _ _ (FilesKept.insert hit rfl (.refl _)))) _) ran
  · exact h.returning (body := fun a => Memory.Mmap.execute (.decode a)) rfl
      (Procs.MmapCall.body_preserves RawCap.memory (fun h file => RawCap.quiet h (Handlers.syncFile _ file)) _) ran
  · exact h.returning (body := fun a => Memory.Mprotect.execute (.decode a)) rfl
      (Procs.protect_body_preserves RawCap.memory _) ran
  · exact h.returning (body := fun a => Memory.Munmap.execute (.decode a)) rfl
      (Procs.unmap_body_preserves RawCap.memory _) ran
  · exact h.returning (body := fun a => Memory.Brk.execute (.decode a)) rfl
      (Procs.break_body_preserves RawCap.memory _) ran
  · exact h.returning (body := fun a => SetTidAddress.execute a.arg1) rfl
      (Procs.tid_address_preserves _ (RawCap.changeTask (fun t => {t with clearChildTid := raw.arg1})
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) ran

section Open
open LinuxUser.Syscalls.Files

private theorem installCap {tid H k} (h : SoloCap tid H k) (tab fd) (f : OpenFile) (closeOnExec) :
    SoloCap tid H (k.installOpenFile tab fd f closeOnExec) := h.of_tables

private theorem openedCap {tid H k rs req} (h : SoloCap tid H k) (choice : Open.Choice k rs req) :
    SoloCap tid H (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨eq,kind⟩ := Opens.opened_source got
    subst next
    refine installCap ?_ _ _ _ _
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split
    · exact h.quiet (Opens.Quiet.truncate ..)
    · exact h
  | created =>
    refine installCap ?_ _ _ _ _
    exact h.quiet Quiet.same
  | failed err why =>
    cases why <;> first | exact h | exact h.quiet Quiet.same | skip
    rename_i state
    cases state <;> first | exact h | exact h.quiet (Opens.Quiet.truncateContents ..)

set_option maxHeartbeats 600000 in
theorem soloOpenCap {tid H k raw ans cpu r} (h : RawCap tid H k)
    (ran : Syscalls.execute k 2 raw ans cpu = .ok r) : RawCap tid H r.kernel ∧ ∃ v, r.outcome = .returns v := by
  apply h.returning (body := fun a => growingStacks (Open.execute (.decode a))) rfl _ ran
  intro c l v base inner
  refine ⟨?_,?_⟩
  · exact (Installs.retry_fields (P := SoloRaw tid) (Q := SoloRaw tid) (fun _ _ _ _ _ _ h => h.quiet (Quiet.grow ..))
      (fun held body => by
        obtain ⟨rs,choice,_,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect body
        exact eq ▸ Src.Copies.opened held choice) base.1 inner)
  · exact Installs.retry_fields (P := SoloCap tid H) (Q := SoloCap tid H) (fun _ _ _ _ _ _ h => h.quiet (Quiet.grow ..))
      (fun held body => by
        obtain ⟨rs,choice,_,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect body
        exact eq ▸ openedCap held choice) base.2 inner

end Open

section Close
open LinuxUser.Syscalls.Files

/-- The close walk, for the credentials. The selected slot names a nonsocket
description, so the release sweep is quiet. -/
theorem soloCloseBodyCap {tid H} (args : Close.Arguments) :
    Files.WriteActions.KernelKeeps (RawCap tid H) (Close.execute args) := by
  intro ctx last val h actual
  refine ⟨soloCloseBody _ h.1 actual,?_⟩
  rw [Close.execute_eq] at actual; unfold Close.executeE at actual
  have rest := Transfers.run_get_bind actual
  dsimp only at rest
  obtain ⟨tab,c1,tableRan,afterTable⟩ := run_bind_ok rest
  obtain ⟨e1,tableAt⟩ := Transfers.run_getFileTable tableRan
  subst c1
  obtain ⟨fd,c2,look,afterFd⟩ := run_bind_ok afterTable
  have kept := Walk.Reads.descriptor _ _ _ look
  cases fd with
  | none => cases afterFd; exact kept ▸ h.2
  | some d =>
    obtain ⟨t,c3,taskRan,afterCaller⟩ := run_bind_ok afterFd
    obtain ⟨e3,caller⟩ := run_getCurrentTask taskRan
    subst c3
    rw [kept] at caller
    have sel := caller
    unfold KernelData.currentTask? at sel
    obtain ⟨id,current,row⟩ := Option.bind_eq_some_iff.mp sel
    obtain rfl := (h.1.1.1.owner _ _ row).1
    simp only [KernelData.currentFileTable?,caller,Option.bind_some] at tableAt
    have kind := h.1.2 row tableAt d.descriptorPresent d.openFilePresent
    split at afterCaller <;> try contradiction
    obtain ⟨choice,c4,_,tail⟩ := run_bind_ok afterCaller
    cases choice
    cases effect : Close.effectE ctx.kernel t d .complete with
    | error err =>
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect] at tail
    | ok pair =>
      obtain ⟨eff,events⟩ := pair
      obtain ⟨next,rfl,release⟩ := Src.Copies.close_effect_release effect
      have base : SoloCap _ _ (ctx.kernel.modifyFileTable t.fileTable (·.erase d.descriptor)) := h.2.of_tables
      have plain : ∀ f, (ctx.kernel.modifyFileTable t.fileTable (·.erase d.descriptor)).openFiles.openFiles.get?
          d.entry.openFileId = some f → ∀ n, f.target ≠ .socket n := by
        intro f hit n
        cases Option.some.inj (d.openFilePresent.symm.trans hit)
        exact kind n
      have finish := base.quiet (Resume.releasePlain plain release)
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect,
        applyEffect,setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,Except.pure] at tail
      obtain ⟨_,rfl⟩ := tail
      exact finish

theorem soloCloseCap {tid H k raw ans cpu r} (h : RawCap tid H k)
    (ran : Syscalls.execute k 3 raw ans cpu = .ok r) : RawCap tid H r.kernel ∧ ∃ v, r.outcome = .returns v :=
  h.returning (body := fun a => Close.execute (.decode a)) rfl (soloCloseBodyCap _) ran

end Close

set_option maxHeartbeats 600000 in
/-- An ioctl on a regular file or pipe leaves the kernel unchanged. -/
theorem soloIoctlCap {tid H k raw ans cpu r} (h : RawCap tid H k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (ran : Syscalls.execute k 16 raw ans cpu = .ok r) :
    RawCap tid H r.kernel ∧ ∃ v, r.outcome = .returns v := by
  apply Walk.dispatch_rel (handler := fun raw => growingStacks (Ioctl.execute (.decode raw)))
    (R := RawCap tid H) (post := fun out => ∃ v, out = .returns v) rfl _ RawCap.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out u => RawCap tid H u ∧ ∃ v, out = .returns v) _ body
  intro c final value growth inner
  have base := h.quiet growth.quiet
  obtain ⟨same,result⟩ := Src.Copies.soloIoctlBody _ (growth.quiet.current.trans cur) (files.quiet growth.quiet) inner
  exact ⟨same ▸ base,result⟩

set_option maxHeartbeats 800000 in
/-- ARCH_SET_FS changes only the saved user entry. -/
theorem soloArchCap {tid H k raw ans cpu r} (h : RawCap tid H k) (call : KernelData.PendingSyscall k tid)
    (option : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (ran : Syscalls.execute k 158 raw ans cpu = .ok r) : RawCap tid H r.kernel ∧ ∃ v, r.outcome = .returns v := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  apply Walk.dispatch_rel
    (handler := Handler.returning fun a => growingStacks (ArchPrctl.execute (a.arg1.setWidth 32) a.arg2))
    (R := RawCap tid H) (post := fun out => ∃ v, out = .returns v) rfl _ RawCap.quiet ran
  intro last out body
  unfold Handler.returning at body
  rw [StateT.run_map] at body
  dsimp only at body
  rw [option] at body
  by_cases bound : raw.arg2.toNat < Memory.Range.taskSize
  · have exactRun := VM.archPrctl_setFS_run (cpu := cpu) (growths := some []) k tid call.task call.entry raw.arg2 ans cur row phase bound
    rw [VM.growingStacks_run_ok _ _ _ _ exactRun] at body
    cases body
    exact ⟨⟨h.1.setTask row _ rfl trivial rfl,h.2.set row _ rfl⟩,_,rfl⟩
  · have scalar : (ArchPrctl.execute ArchPrctl.ARCH_SET_FS raw.arg2).run
        ⟨k,ans,[],some [],cpu⟩ = .ok (Errno.EPERM.result,⟨k,ans,[],some [],cpu⟩) := by
      simp [ArchPrctl.execute,ArchPrctl.ARCH_SET_FS,ArchPrctl.ARCH_GET_CPUID,ArchPrctl.ARCH_SET_CPUID,
        ArchPrctl.ARCH_GET_XCOMP_SUPP,ArchPrctl.ARCH_GET_XCOMP_PERM,ArchPrctl.ARCH_GET_XCOMP_GUEST_PERM,
        ArchPrctl.ARCH_REQ_XCOMP_PERM,ArchPrctl.ARCH_REQ_XCOMP_GUEST_PERM,Nat.le_of_not_gt bound]
      <;> rfl
    rw [VM.growingStacks_run_ok _ _ _ _ scalar] at body
    cases body
    exact ⟨h,_,rfl⟩

/-! ## exit_group and the group-fatal path -/

section Exit
open LinuxUserProofs.VM

local macro "lx_checkInitExit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))
local macro "lx_commitGroup%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.commitGroup))

/-- The credential half of `soloAdvanceRaw`. -/
theorem soloAdvanceCap {tid H work clear} {ctx last : Context} {out task}
    (h : RawCap tid H ctx.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : RawCap tid H last.kernel := by
  refine ⟨soloAdvanceRaw h.1 ordinary cur row phase ran,?_⟩
  have wait : work.wait = none := by simpa only [phase,SoloMode] using h.1.1.2.1 tid task row
  cases stage : work.stage with
  | cleanup =>
    have waits : GateWaits ctx.kernel := by
      intro id t entry wt hit blocked
      have mode := h.1.1.2.1 id t hit
      simp only [blocked,SoloMode] at mode
    obtain ⟨_,v,w,frame,_,eq⟩ := cleanupRaw cur row waits stage ran
    rw [eq]
    exact (h.2.memory frame).exitWork tid w
  | release =>
    let k := ctx.kernel
    let base := finishExitStage k tid work .notify
    let marked := {task with phase := .exiting {work with stage := .notify}}
    have one := h.1.1.1.singleton row
    have rows : base.tasks.toList = [(tid,marked)] :=
      Src.Copies.aloneModify k tid task _ row one
    -- lean-x86: `releaseDeparted` returns the kernel alone, and the stage installs it
    -- with `setReleased`.
    have released : base.releaseDeparted [task] = .ok base :=
      releaseDeparted_terminal (k := base) (departed := [task])
        (by simp [rows,marked,Task.holdsResources,Task.exitWork])
    have raw := exit_release_run k tid task work clear ctx.answers ctx.events ctx.failedGrowths ctx.cpu cur row stage
    rw [released] at raw
    rw [raw] at ran
    first
      | (cases ran; exact h.2.exitWork tid _)
      | (simp only [setReleased_run] at ran; cases ran; exact h.2.exitWork tid _)
  | notify =>
    obtain ⟨proc,group,_⟩ := h.1.1.1.group task row
    have pid := (h.1.1.1.owner _ _ row).2
    have group : ctx.kernel.process? task.process = some proc := pid ▸ group
    let retired := retireExitTask ctx.kernel tid task.process
    have empty := Src.Copies.retired_empty
      ctx.kernel tid task row (h.1.1.1.singleton row)
    obtain ⟨f,_,lookup⟩ := Src.Copies.ProcessesKept.retire
      ctx.kernel tid task.process task.process
    have entry : retired.process? task.process = some (f proc) := by rw [lookup,group]; rfl
    obtain ⟨adopted,q,reparent,gone,found,_,_,_⟩ := reparent_last_ordinary retired tid task (f proc)
      ctx empty entry (by simp [ProcessId.requireNotGlobalInit,pid,ordinary])
      (fun bad => (ordinary (pid ▸ bad)).elim)
    have list : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans gone)
    have check : ((lx_checkInitExit%) adopted task.process).run ctx = .ok ((),ctx) := by
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))))
      simp [ProcessId.requireNotGlobalInit,pid,ordinary]; rfl
    have currentTask : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?,cur,row]
    apply SoloCap.empty
    simp only [Exit.advance,getCurrent,getCurrentTask,cur,currentTask,stage,
      StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at ran
    simp only [retired,retireExitTask] at reparent
    rw [reparent] at ran
    simp only [bind,Except.bind,list,List.any_nil,Bool.false_eq_true,ite_false] at ran
    simp only [StateT.bind,StateT.run] at check ran
    rw [check] at ran
    simp only [bind,Except.bind,found,finishProcess_last adopted _ q _ _ found gone] at ran
    cases parent : q.parentThread.isSome <;> simp only [parent,Bool.false_eq_true,ite_false,ite_true] at ran
    · cases ep : q.externalParent.isNone <;> rw [ep] at ran <;> cases ran <;> exact gone
    · cases ran

/-- `soloRunStages`, carrying `SoloCap`. -/
theorem soloRunStagesCap {tid H} (ordinary : tid.toProcessId ≠ .namespaceInit) (who stages clear) :
    Files.WriteActions.KernelKeeps (RawCap tid H) (Exit.runStages who stages clear) := by
  intro ctx last v h ran
  unfold Exit.runStages at ran
  obtain ⟨_,mid,looped,tail⟩ := run_bind_ok ran
  cases tail
  refine Walk.loop_kept _ _ (fun due _ c l v inv body => ?_) h looped
  have action := Transfers.run_get_bind body
  try dsimp only at action
  split at action
  · rename_i work picked
    split at action
    · obtain ⟨_,c1,set,rest⟩ := run_bind_ok action
      cases set
      obtain ⟨_,c2,advanced,finish⟩ := run_bind_ok rest
      cases finish
      obtain ⟨t,row,exiting⟩ := Option.bind_eq_some_iff.mp picked
      have phase : t.phase = .exiting work := by
        unfold Task.exitWork at exiting
        split at exiting
        · cases exiting; assumption
        · contradiction
      obtain rfl := (inv.1.1.1.owner who t row).1
      exact soloAdvanceCap (ctx := {c with kernel := {c.kernel with current := some who}})
        (inv.current _) ordinary rfl row phase advanced
    · cases action; exact inv
  · cases action; exact inv

/-- Group commitment keeps every credential and the host facts. -/
private theorem soloCommitCap {tid H pid status} :
    Files.WriteActions.KernelKeeps (RawCap tid H)
      ((lx_commitGroup%) pid status) := by
  intro ctx last members h ran
  refine ⟨Src.Copies.soloCommit h.1 ran,?_⟩
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    exact h.2.staged pid group status (ctx.kernel.threadsInOrder pid)

/-- `soloFatalRaw`, carrying `SoloCap`. -/
theorem soloFatalCap {tid H} (ordinary : tid.toProcessId ≠ .namespaceInit) (pid status) :
    Files.WriteActions.KernelKeeps (RawCap tid H) (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  rw [Files.check_init_exit_eq]
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read (Execs.reads_liftRequire _)) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq soloCommitCap (fun members => ?_)
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq (fun h ran => ?_) (fun _ => ?_)
  · cases ran; exact RawCap.current h none
  · split
    · refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => Files.WriteActions.KernelKeeps.ret _)
      intro c last v h ran
      apply Walk.loop_kept _ _ _ h ran
      intro x _ _ _ _
      apply Files.WriteActions.KernelKeeps.seq (soloRunStagesCap ordinary _ _ _)
      intro _; exact Files.WriteActions.KernelKeeps.ret _
    · exact Files.WriteActions.KernelKeeps.ret _

private theorem soloGroupCap {tid H} {ctx last : Context} {status out} (h : RawCap tid H ctx.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (body : (Exit.group status).run ctx = .ok (out,last)) :
    RawCap tid H last.kernel ∧ out = .exits := by
  unfold Exit.group at body
  obtain ⟨who,c1,getId,afterId⟩ := run_bind_ok body
  obtain ⟨same,sel⟩ := run_getCurrent getId
  subst c1
  obtain ⟨task,c2,getTask,afterTask⟩ := run_bind_ok afterId
  obtain ⟨same,atTask⟩ := run_getCurrentTask getTask
  subst c2
  have read := Transfers.run_get_bind afterTask
  try dsimp only at read
  obtain ⟨_,c3,checked,afterCheck⟩ := run_bind_ok read
  rw [Files.check_init_exit_eq] at checked
  cases permitted : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [permitted] at checked; contradiction
  | ok v =>
    simp only [permitted,liftRequire] at checked
    cases checked
    obtain ⟨members,c4,commit,afterCommit⟩ := run_bind_ok afterCheck
    have marked : RawCap tid H c4.kernel := soloCommitCap h commit
    have unguarded := Walk.run_unless afterCommit
    obtain ⟨yield,c5,readYield,afterYield⟩ := run_bind_ok unguarded
    -- lean-x86: exit_group reads an `Exit.YieldChoice`, then an `Exit.LastHolderChoice`.
    have kept := Walk.Reads.yieldChoice readYield
    split at afterYield
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok afterYield
      cases set; cases done_
      exact ⟨(kept ▸ marked : RawCap tid H c5.kernel).current none,rfl⟩
    · have k := Transfers.run_get_bind afterYield
      try dsimp only at k
      obtain ⟨choice,c6,read,rest⟩ := run_bind_ok k
      have same := Walk.Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : RawCap tid H c.kernel)
          (each : ∀ x r, Files.WriteActions.KernelKeeps (RawCap tid H) (f x r))
          (ran : (do
            Exit.runStages who [.cleanup,.release,.notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o,l)) : RawCap tid H l.kernel ∧ o = .exits := by
        obtain ⟨_,c7,staged,afterStage⟩ := run_bind_ok ran
        have alive := soloRunStagesCap ordinary _ _ _ prior staged
        obtain ⟨_,c8,looped,tail⟩ := run_bind_ok afterStage
        cases tail
        exact ⟨Walk.loop_kept _ _ (fun x _ _ _ _ => each x ⟨⟩) alive looped,rfl⟩
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at rest
      apply finish (same ▸ kept ▸ marked) _ rest
      intro x r
      split
      · apply Files.WriteActions.KernelKeeps.seq (soloRunStagesCap ordinary _ _ _)
        intro _; exact Files.WriteActions.KernelKeeps.ret _
      · exact Files.WriteActions.KernelKeeps.ret _

set_option maxHeartbeats 600000 in
theorem soloExitGroupCap {tid H k raw ans cpu r} (h : RawCap tid H k) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (ran : Syscalls.execute k 231 raw ans cpu = .ok r) : RawCap tid H r.kernel ∧ r.outcome = .exits := by
  apply Walk.dispatch_rel (handler := fun a => growingStacks (Exit.group (a.arg1.setWidth 32)))
    (R := RawCap tid H) (post := (· = .exits)) rfl _ RawCap.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out k => RawCap tid H k ∧ out = .exits) _ body
  intro c l v grows actual
  exact soloGroupCap (h.quiet grows.quiet) ordinary actual

end Exit

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

/-! ## Read and write transfers -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloCapIO
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk

local macro "lx_notifyAfterWrite%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))
local macro "lx_notifyReaders%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))
local macro "lx_notifyWriters%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyWriters))
local macro "lx_pipeOf%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))
local macro "lx_readIterator%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))
local macro "lx_readPass%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))
local macro "lx_setPipe%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))
local macro "lx_writePass%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))

abbrev Keeps (tid : Tid) (H : KernelData.HostFacts) {α : Type} (op : SysM α) :=
  Files.WriteActions.KernelKeeps (SoloCap tid H) op

variable {tid : Tid} {H : KernelData.HostFacts} {k : KernelData}

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps tid H (f x a)) : Keeps tid H (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps tid H (f i a)) : Keeps tid H (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

macro "cap_io_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.getState
  | with_reducible exact Procs.action_read Walk.Reads.task
  | with_reducible exact Procs.action_read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

theorem map {α β} (f : α → β) {a : SysM α} (kept : Keeps tid H a) :
    Keeps tid H (f <$> a) := by
  intro ctx last out h ran
  rw [StateT.run_map] at ran
  cases one : a.run ctx with
  | error => rw [one] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [one] at ran
    cases ran
    exact kept h one

private theorem deviceGap (call : String) (metadata : FileMetadata) :
    Keeps tid H (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' cap_io_step

/-- The `O_DIRECT` gap check (lean-x86) only reads the description. -/
private theorem directGap {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : Keeps tid H (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' cap_io_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Keeps tid H (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' cap_io_step

private theorem readEffect {table : FileTable} (s : SoloCap tid H k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    Keeps tid H (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.offset_after (Quiet.copy (by assumption)) context.openFilePresent _))
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.copy (by assumption)))
    | cap_io_step

theorem readFile {table : FileTable} (s : SoloCap tid H k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps tid H (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply readChoice
    | with_reducible apply Procs.action_read (Reads.access ..)
    | cap_io_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Keeps tid H (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible apply ih | cap_io_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Keeps tid H (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' cap_io_step

private theorem readvEffect {table : FileTable} (s : SoloCap tid H k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    Keeps tid H (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.offset_after (Quiet.iovecs (by assumption)) context.openFilePresent _))
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.iovecs (by assumption)))
    | cap_io_step

theorem readvFile {table : FileTable} (s : SoloCap tid H k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps tid H (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | cap_io_step

/-- One copy-out (`writeUserBytesEnd`, lean-x86), complete or faulted part way. -/
private theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps tid H (writeUserBytesEnd address bytes n full) := by
  intro c last ok h ran
  exact h.memory (Procs.MemoryFrame.writeEnd ran)

private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps tid H (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | cap_io_step

/-- The pipe read pass's reply count, its bound, and the discarded copy (lean-x86). -/
private theorem replyCount : Keeps tid H readCount := by
  unfold readCount
  repeat' cap_io_step

private theorem drop {α : Type} {op : SysM α} (kept : Keeps tid H op) : Keeps tid H (discard op) := by
  show Keeps tid H (op >>= fun _ => pure PUnit.unit)
  repeat' first | exact kept | cap_io_step

private theorem chosen (available count : Nat) : Keeps tid H (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount
  repeat' cap_io_step

theorem pipeOf (id : PipeId) : Keeps tid H
    ((lx_pipeOf%) id) := by
  apply Procs.action_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps tid H
    ((lx_setPipe%) id p) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet Quiet.same

theorem notifyReaders (id : PipeId) : Keeps tid H
    ((lx_notifyReaders%) id) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet (Quiet.notifyPipeReaders ..)

theorem notifyWriters (id : PipeId) : Keeps tid H
    ((lx_notifyWriters%) id) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet (Quiet.notifyPipeWriters ..)

private theorem readPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool) :
    Keeps tid H ((lx_readPass%) f opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible exact replyCount
    | with_reducible apply drop
    | with_reducible apply chosen
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | with_reducible apply SoloCap.block
    | cap_io_step

private theorem readIterator (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) :
    Keeps tid H ((lx_readIterator%) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | cap_io_step

theorem pipeScalar (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf n : BitVec 64) :
    Keeps tid H (Pipe.read f opened id buf n) := by
  unfold Pipe.read
  apply readIterator

theorem pipeVector (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (n : BitVec 32) :
    Keeps tid H (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply readIterator | with_reducible apply Procs.action_read (Reads.importIovecs ..) | cap_io_step

private theorem transferRows {ctx : Context} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : SoloFileRows tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) :
    (∃ p, d.openFile.target = .pipe p) ∨ ∃ i, d.openFile.target = .file i := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,
    Option.bind_eq_some_iff] at found
  obtain ⟨_,row,tableAt⟩ := found
  exact files row tableAt d.descriptorPresent d.openFilePresent

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : SoloCap tid H ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : SoloCap tid H last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ h
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ test).trans same
    have after : SoloCap tid H c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after
    · have kinds := transferRows cur files found d
      simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | exact readFile h d _ _ _ after tail
        | exact pipeScalar _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : SoloCap tid H ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : SoloCap tid H last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ h
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : SoloCap tid H c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after
    · have kinds := transferRows cur files found d
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact map _ (readvFile h d _ _ _) after tail
        | exact pipeVector _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

set_option maxHeartbeats 700000 in
theorem readReplyCap {tid H k nr raw ans cpu r} (h : SoloCap tid H k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (number : nr = 0 ∨ nr = 19)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) : SoloCap tid H r.kernel := by
  rcases number with rfl | rfl
  · apply (Walk.dispatch_rel (handler := fun a => growingStacks (Read.execute (.decode a)))
      (R := SoloCap tid H) (post := fun _ => True) rfl _ SoloCap.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloCap tid H u ∧ True) _ body
    intro c last v grows inner
    exact ⟨readBody _ (h.quiet grows.quiet) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner,trivial⟩
  · apply (Walk.dispatch_rel (handler := fun a => growingStacks (Readv.execute (.decode a)))
      (R := SoloCap tid H) (post := fun _ => True) rfl _ SoloCap.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloCap tid H u ∧ True) _ body
    intro c last v grows inner
    exact ⟨readvBody _ (h.quiet grows.quiet) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner,trivial⟩

private theorem pipeSignal {tid H} (ordinary : tid.toProcessId ≠ .namespaceInit) (target : Tid) (receiver : Task) :
    Files.WriteActions.KernelKeeps (RawCap tid H) (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out old ran
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have base : RawCap tid H mid.kernel := eq ▸ old
  cases delivery with
  | dropped => cases tail; exact base
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine ⟨⟨⟨base.1.1.1.modifyTask target _ (fun _ => rfl),base.1.1.2.1.modify target _ (fun _ ok => ok),base.1.1.2.2⟩,?_⟩,
      base.2.modify target _ (fun _ => rfl)⟩
    intro t tab fd slot f row atTable desc hit
    rw [task?_modifyTask] at row
    split at row
    · subst target
      obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
      exact base.1.2 found atTable desc hit
    · exact base.1.2 row atTable desc hit
  | fatal =>
    obtain ⟨caller,next,read,fatal⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask read
    exact soloFatalCap ordinary _ _ base fatal

private theorem notifyAfter (id : PipeId) (first : Bool) : Keeps tid H
    ((lx_notifyAfterWrite%) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | cap_io_step

private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps tid H (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible exact Procs.action_read Reads.space | cap_io_step

private theorem pipeReadState (id : PipeId) : Reads
    ((lx_pipeOf%) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem discardAnswer : Keeps tid H (discard readAnswer) := by
  rintro ⟨k,ans,events,failed,cpu⟩ _ _ h ran
  cases ans <;> cases ran; exact h

private theorem peeked (count : Nat) : Keeps tid H (peekAnswers count) := by
  unfold peekAnswers
  repeat' cap_io_step

/-- The write pass's failure choice (lean-x86): the reply's chunk and errno, read ahead. -/
private theorem writeChoice (chunks : Nat) : Keeps tid H (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peeked _ | with_reducible exact discardAnswer | cap_io_step

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem writePass {tid H} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id bs n written first)
    {c last : Context} {out} (h : RawCap tid H c.kernel)
    (ran : ((lx_writePass%)
      file opened id bs n written first).run c = .ok (out,last)) : SoloCap tid H last.kernel := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
  obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok ran
  have base : RawCap tid H mid.kernel := pipeReadState id got ▸ h
  have tail := Transfers.run_get_bind rest
  change (ite ((!mid.kernel.pipeHasReader id) = true) _ _ : SysM Outcome).run mid = .ok (out,last) at tail
  by_cases missing : (!mid.kernel.pipeHasReader id) = true
  · rw [ite_eq_left missing] at tail
    obtain ⟨who,c1,select,afterSelection⟩ := run_bind_ok tail
    obtain ⟨sameSelection,_⟩ := run_getCurrent select
    subst c1
    obtain ⟨task,c2,read,afterTask⟩ := run_bind_ok afterSelection
    obtain ⟨sameTask,_⟩ := run_getCurrentTask read
    subst c2
    obtain ⟨sent,c3,signal,afterSignal⟩ := run_bind_ok afterTask
    have after := pipeSignal ordinary who task base signal
    obtain ⟨_,c4,notify,finish⟩ := run_bind_ok afterSignal
    have held := notifyAfter id first after.2 notify
    split at finish <;> cases finish <;> exact held
  · rw [ite_eq_right missing] at tail
    have keep : ∀ {α} {op : SysM α} {v}, Keeps tid H op → op.run mid = .ok (v,last) → SoloCap tid H last.kernel :=
      fun kept acted => kept base.2 acted
    apply keep _ tail
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply writeChoice
      | with_reducible apply setPipe
      | with_reducible apply notifyAfter
      | with_reducible apply notifyReaders
      | with_reducible apply SoloCap.block
      | with_reducible exact discardAnswer
      | cap_io_step

private theorem writeScalar {tid H} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : RawCap tid H c.kernel) (ran : (Pipe.write file opened id buf n).run c = .ok (out,last)) :
    SoloCap tid H last.kernel := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact h.2
  · exact writePass ordinary _ _ _ _ _ _ _ h ran

private theorem writeVector {tid H} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : RawCap tid H c.kernel) (ran : (Pipe.vector file opened id buf n true).run c = .ok (out,last)) :
    SoloCap tid H last.kernel := by
  unfold Pipe.vector at ran
  obtain ⟨v,mid,got,rest⟩ := run_bind_ok ran
  have after : RawCap tid H mid.kernel := Reads.importIovecs _ _ got ▸ h
  cases v <;> dsimp only at rest
  · cases rest; exact after.2
  · cases rest; exact after.2
  · exact writePass ordinary _ _ _ _ _ _ _ after rest

/-- Copy of the private `SoloIOR.WritablePipes`: at a safe solo cut the engine can write only to
a pipe. -/
private def WritablePipes (tid : Tid) (k : KernelData) : Prop :=
  ∀ {t tab fd slot f}, k.task? tid = some t → k.fileTable? t.fileTable = some tab →
    tab.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    f.Writable → ∃ p, f.target = .pipe p

private theorem WritablePipes.atPrefix {loaded tid ports past s} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    WritablePipes tid s.external := by
  have cut := (extend_solo_prefix hist prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  intro t tab fd slot f row atTab desc hit writable
  have seen : LinuxUserPrelude.descriptorFile? s tid fd = some f := by
    simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,row,atTab,desc,Option.bind_some,hit]
  rcases opened _ _ seen with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨_,ro⟩
  · exact ⟨_,hp⟩
  · exact ⟨_,hp⟩
  · rcases writable.2 with one | two <;> omega

private theorem WritablePipes.grows {tid k u} (h : WritablePipes tid k) (g : KernelFrame.Grows k u) :
    WritablePipes tid u := by
  apply g.induct_state (A := WritablePipes tid) @h
  intro v id start count region hit old
  unfold StackGrowth.grow
  split <;> exact old

private theorem writableTarget {ctx : Context} {tid} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : WritablePipes tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) (access : WriteAccess d) : ∃ p, d.openFile.target = .pipe p := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨_,row,atTable⟩ := found
  exact files row atTable d.descriptorPresent d.openFilePresent access.writable

private theorem writeBody {tid H} (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Write.Arguments)
    {ctx last : Context} {out}
    (h : RawCap tid H ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Write.execute args).run ctx = .ok (out,last)) : SoloCap tid H last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact (same ▸ h).2
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ test).trans same
    have after : RawCap tid H c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after.2
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access.toWriteAccess
      try simp only [pure_bind] at tail
      unfold FileOperations.write at tail
      split at tail <;> first
        | exact writeScalar ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

private theorem writevBody {tid H} (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Writev.Arguments)
    {ctx last : Context} {out}
    (h : RawCap tid H ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : SoloCap tid H last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact (same ▸ h).2
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ test).trans same
    have after : RawCap tid H c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after.2
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access
      try simp only [pure_bind] at tail
      unfold FileOperations.writev at tail
      split at tail <;> first
        | exact writeVector ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

set_option maxHeartbeats 700000 in
theorem writeReplyCap {loaded tid H ports past s nr raw ans cpu r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : RawCap tid H s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : s.external.current = some tid) (number : nr = 1 ∨ nr = 20)
    (ran : Syscalls.execute s.external nr raw ans cpu = .ok r) : SoloCap tid H r.kernel := by
  have files : WritablePipes tid s.external := WritablePipes.atPrefix safe hist before
  rcases number with rfl | rfl
  · apply (Walk.dispatch_rel (handler := fun a => growingStacks (Write.execute (.decode a)))
      (R := SoloCap tid H) (post := fun _ => True) rfl _ SoloCap.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloCap tid H u ∧ True) _ body
    intro c last v grows inner
    exact ⟨writeBody ordinary _ (h.quiet grows.quiet) (files.grows grows) (grows.quiet.current.trans cur) inner,trivial⟩
  · apply (Walk.dispatch_rel (handler := fun a => growingStacks (Writev.execute (.decode a)))
      (R := SoloCap tid H) (post := fun _ => True) rfl _ SoloCap.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloCap tid H u ∧ True) _ body
    intro c last v grows inner
    exact ⟨writevBody ordinary _ (h.quiet grows.quiet) (files.grows grows) (grows.quiet.current.trans cur) inner,trivial⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloCapIO

/-! ## Completion and the walk -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

local macro "lx_finishSignalDelivery%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.finishSignalDelivery))
local macro "lx_killProcessStep%" : term => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.killProcessStep)
  `(@$fn:ident)

/-- The return to user space keeps every credential and the host facts. -/
theorem soloRefreshCap {tid H who s u es out} (old : SoloCap tid H s.external)
    (step : Rseq.onUserReturn who (.next s es) = .next u out) : SoloCap tid H u.external ∧ out = es := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external who with
  | error err => rw [ran] at step; cases err <;> contradiction
  | ok k =>
    rw [ran] at step
    cases step
    refine ⟨?_,rfl⟩
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · let R := fun k u => SoloCap tid H k → SoloCap tid H u
      exact Files.refresh_relation R (fun _ => id) (fun a b => b ∘ a)
        (fun copied base => base.memory (Procs.MemoryFrame.copy copied))
        (fun k t base => base.modify t Rseq.clear (fun _ => rfl))
        (fun k t base => base.modify t _ (fun _ => rfl)) ran old
    · cases ran; exact old

private theorem dequeueCap {tid H who k t} (h : SoloCap tid H k) (row : k.task? who = some t) (info : Signal.Info) :
    SoloCap tid H (Files.dequeueSignal k who t info) := by
  unfold Files.dequeueSignal
  split
  · refine SoloCap.modify ?_ _ _ (fun _ => rfl)
    exact h.set row _ rfl
  · refine SoloCap.modify ?_ _ _ (fun _ => rfl)
    exact h.of_tables

/-- `soloKill`, for the credentials: the staged group keeps them and the inline path is not live. -/
private theorem soloKillCap {tid H s u es out status} (h : SoloReturning tid s.external)
    (cap : SoloCap tid H s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (step : (lx_killProcessStep%) s tid.toProcessId status es false = .next u out) :
    SoloCap tid H u.external := by
  obtain ⟨t,row,user,files⟩ := h.active
  obtain ⟨proc,group,_⟩ := h.facts.1.group t row
  have pid := (h.facts.1.owner _ _ row).2
  have belongs : (tid,t) ∈ s.external.threadsInOrder tid.toProcessId := by
    simp [KernelData.threadsInOrder,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,pid]
  have edge : (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal tid.toProcessId status) with
      | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
      | .error err => .ofStop .unsupportedForm err) = .next u out := step
  by_cases work : t.robustHead ≠ 0 ∨ t.clearChildTid ≠ 0
  · have raw := fatalWithCleanup status group belongs work ordinary
    rw [raw] at edge
    cases edge
    exact cap.staged _ _ _ _
  · have zero : t.robustHead = 0 := Classical.byContradiction (fun bad => work (.inl bad))
    have clear : t.clearChildTid = 0 := Classical.byContradiction (fun bad => work (.inr bad))
    cases raw : Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal tid.toProcessId status) with
    | error err => rw [raw] at edge; cases err <;> contradiction
    | ok r =>
      have events := inlineFatalReports status row (h.facts.1.singleton row) (.inl user)
        (pid ▸ group) (pid ▸ ordinary) zero clear files (pid ▸ raw)
      simp only [raw,events] at edge
      cases edge
      simp only [Ladder.exitStatus?,List.findSome?_append,List.findSome?_cons] at live
      cases h : es.findSome? (fun | .exit _ st => some st | _ => none) <;> simp at live

private theorem soloScanCap {tid H s u es out} (fuel : Nat) (old : SoloReturning tid s.external)
    (cap : SoloCap tid H s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es none {} = .next u out) : SoloCap tid H u.external := by
  have finish {s : KernelState} (h : SoloCap tid H s.external)
      (r : (lx_finishSignalDelivery%)
        {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
          s.external.modifyTask tid fun t => {t with sharedSignalWake := false} else s.external}
        es none = .next u out) : SoloCap tid H u.external := by
    split at r <;> rw [KernelFrame.finish_external r]
    · exact h.modify _ _ (fun _ => rfl)
    · exact h
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finish cap ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish cap ran
    rename_i task row
    split at ran <;> try exact finish cap ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc found
    let k := Files.dequeueSignal s.external tid task info
    have after := Src.Copies.SoloReturning.dequeue old row info
    have capAfter : SoloCap tid H k := dequeueCap cap row info
    have retry (next : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es none {} = .next u out) :=
      ih after capAfter next
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have disposition : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases old.facts.2.2 _ _ found _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [disposition,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran
      · exact retry ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        rename_i core
        have pid := (old.facts.1.owner _ _ row).2
        apply soloKillCap (s := {s with external := k}) (es := es) (status := .killed info.number core) after capAfter
          ordinary live
        rw [← pid]
        exact ran

private theorem soloDeliverCap {tid H s u es out} (old : SoloReturning tid s.external) (cap : SoloCap tid H s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignals P s tid es = .next u out) : SoloCap tid H u.external := by
  have keep (res : Step.Result) (run : Rseq.onUserReturn tid res = .next u out)
      (pre : ∀ v ev, res = .next v ev → Ladder.exitStatus? ev = none → SoloCap tid H v.external) :
      SoloCap tid H u.external := by
    cases res with
    | next v events =>
      have same : out = events := by
        cases refresh : Rseq.refreshIfNotified v.external tid with
        | error err => cases err <;> simp [Rseq.onUserReturn,refresh,Step.Result.ofStop] at run
        | ok k => simp only [Rseq.onUserReturn,refresh,Step.Result.next.injEq] at run; exact run.2.symm
      exact (soloRefreshCap (pre v events rfl (same ▸ live)) run).1
    | _ => cases run
  unfold Engine.deliverSignals at ran
  apply keep _ ran
  intro v events result allowed
  obtain ⟨task,row,_⟩ := old.active
  simp only [row] at result
  split at result
  · exact soloScanCap _ old cap ordinary allowed result
  · rw [KernelFrame.finish_external result]; exact cap

/-- `soloCompleteReturn`, for the credentials. -/
theorem soloCompleteReturnCap {tid H s u} {r : Syscalls.Result} {value es}
    (ordinary : tid.toProcessId ≠ .namespaceInit)
    (raw : SoloFacts tid r.kernel) (cap : SoloCap tid H r.kernel)
    (files : ∀ c : KernelData.PendingSyscall r.kernel tid, VM.TerminalFilesQuiet r.kernel c.task.fileTable)
    (returned : r.outcome = .returns value) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloCap tid H u.external := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,returned] at step
  split at step <;> try contradiction
  split at step
  · have gaps : ∀ (c : Prop) [Decidable c] (a b),
        (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
      intro c _ a b
      split <;> nofun
    exact (gaps _ _ _ step).elim
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp only [caller] at step; contradiction
  | some c =>
    simp only [caller] at step
    let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
    have row := TaskAt.lookup c.toTaskAt
    apply soloDeliverCap (s := resumed) (es := r.events) _ _ ordinary live step
    · have updated := raw.set row {c.task with phase := .user} rfl trivial
      refine ⟨updated,{c.task with phase := .user},?_,rfl,files c⟩
      change (r.kernel.setTask tid _).task? tid = _
      rw [task?_setTask,ite_eq_left rfl]
    · exact cap.set row _ rfl

/-- `soloCompleteTransfer`, for the credentials. -/
theorem soloCompleteTransferCap {tid H s u es} {r : Syscalls.Result} (raw : SoloTransfer tid r.kernel)
    (cap : SoloCap tid H r.kernel)
    (shape : Walk.NoRestore r.outcome) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (clean : NoHiddenCompletions u) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloCap tid H u.external := by
  rcases raw with held | ⟨t,e,w,sel,row,phase⟩
  · cases out : r.outcome with
    | returns v =>
      exact soloCompleteReturnCap ordinary held.1 cap
        (fun c => SoloNonSocket.terminal held.2 (TaskAt.lookup c.toTaskAt)) out live step
    | exits => rw [(completeSyscall_exits out step).1]; exact cap
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | blocked =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
      split at step <;> try contradiction
      split at step
      · cases step; exact cap.of_tables
      · split at step <;> try contradiction
        rename_i task hit
        have ok := held.1.2.1 tid _ hit
        contradiction
  · have pending : r.kernel.pendingSyscall? tid = none := by
      cases found : r.kernel.pendingSyscall? tid with
      | none => rfl
      | some c =>
        obtain ⟨_,atTask,call⟩ := pendingSyscall_lookup c
        cases Option.some.inj (row.symm.trans atTask)
        rw [phase] at call; contradiction
    cases out : r.outcome with
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | exits =>
      simp [Engine.completeSyscall,Rseq.guardTransition,out,row,phase,Task.exitWork,sel] at step
      split at step <;> contradiction
    | returns v =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out,pending] at step
      -- lean-x86: a returned restart code is one of two gaps.
      have gaps : ∀ (c : Prop) [Decidable c] (a b) (x : KernelState) (y : List Event),
          (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next x y := by
        intro c _ a b x y
        split <;> nofun
      repeat' (split at step <;> try contradiction)
      all_goals exact (gaps _ _ _ _ _ step).elim
    | blocked =>
      obtain ⟨after,found,wait⟩ := Option.map_eq_some_iff.mp
        (Src.Copies.blockedObserved out row phase step)
      exact ((clean tid after found).2.1 _ _ wait).elim

/-- `soloPendingAllowed`, for the credentials. -/
theorem soloPendingAllowedCap {loaded tid H ports past s u es nr raw ans r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloFacts tid s.external) (cap : SoloCap tid H s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (call : KernelData.PendingSyscall s.external tid) (ok : Llama2c.argsOk nr.toNat raw = true)
    (ran : Syscalls.execute s.external nr raw ans (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (step : Engine.step P s (.reply ans) = .next u es)
    (live : Ladder.exitStatus? es = none) : SoloCap tid H u.external := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : RawCap tid H s.external := ⟨⟨h,files.nonSocket⟩,cap⟩
  rcases Src.Copies.soloNumbers ok with read | write | rfl | number
  · obtain ⟨after,shape⟩ := SoloIO.readReply base.1 files call.selected read ran
    exact soloCompleteTransferCap after (SoloCapIO.readReplyCap cap files call.selected read ran) shape ordinary
      (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,shape⟩ := SoloIO.writeReply safe hist before base.1 ordinary call.selected write ran
    exact soloCompleteTransferCap after (SoloCapIO.writeReplyCap safe hist before base ordinary call.selected write ran)
      shape ordinary (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,exits⟩ := soloExitGroupCap base ordinary ran
    rw [(completeSyscall_exits exits done_).1]
    exact after.2
  · have rawFacts : RawCap tid H r.kernel ∧ ∃ v, r.outcome = .returns v := by
      rcases number with rfl | rfl | rfl | ⟨rfl,option⟩ | basic
      · exact soloOpenCap base ran
      · exact soloCloseCap base ran
      · exact soloIoctlCap base files call.selected ran
      · exact soloArchCap base call option ran
      · exact soloBasicCap base basic ran
    obtain ⟨after,v,returns⟩ := rawFacts
    exact soloCompleteReturnCap ordinary after.1.1 after.2
      (fun c => SoloNonSocket.terminal after.1.2 (TaskAt.lookup c.toTaskAt)) returns live done_

/-- `SoloCap` along an admitted standalone prefix that has not published its exit, with the
loaded host facts. The walk of `soloRobustAtPrefix`, carrying `SoloCap` next to `SoloFacts`. -/
theorem soloCapAtPrefix {b req weights run loaded past s}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    SoloCap run.tid loaded.external.hostFacts s.external := by
  have stand := launch.2.1
  have psafe : Llama2c.PrefixSafe loaded run.tid soloPorts := safe _ _ _ _ _ _ _ _ stand
  have ordinary : run.tid.toProcessId ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
  have walk {j} (rest : List Edge) (tail : AdmittedEdges j rest s)
      (noExit : ∀ e ∈ rest, Ladder.exitStatus? e.events = none) {pre}
      (history : AdmittedEdges loaded pre j) (prior : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
      (held : SoloFacts run.tid j.external ∧ SoloCap run.tid loaded.external.hostFacts j.external) :
      SoloCap run.tid loaded.external.hostFacts s.external := by
    induction rest generalizing j pre with
    | nil => exact (show j = s from tail) ▸ held.2
    | cons e rest ih =>
      obtain ⟨rfl,step,remaining⟩ := tail
      have allowed := noExit e List.mem_cons_self
      obtain ⟨⟨old,modes,actions⟩,cap⟩ := held
      have cut := (extend_solo_prefix history prior []).1
      simp only [Ladder.trace,List.append_nil] at cut
      have clean : NoHiddenCompletions e.before :=
        cut ▸ (ProvableZdr.Gate.LinuxLemmas.prefix_state psafe (pre.map Edge.decision)).completions
      apply ih remaining (fun a m => noExit a (List.mem_cons_of_mem _ m))
        (Src.Copies.append_edges
          history (show AdmittedEdges e.before [e] e.after from ⟨rfl,step,rfl⟩))
      · intro x member
        rcases List.mem_append.mp member with before | last
        · exact prior x before
        · exact List.mem_singleton.mp last ▸ allowed
      · cases decision : e.decision with
        | network id ev =>
          rw [decision] at step
          exact ⟨⟨old.network step,modes.network step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩,
            cap.network step⟩
        | trigger id ans =>
          rw [decision] at step
          exact ⟨⟨old.trigger step,modes.trigger step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩,
            cap.trigger step⟩
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid =>
          rw [decision] at step
          exact ⟨⟨old.reap step,modes.reapStep step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩,
            cap.reapStep step⟩
        | run i =>
          rw [decision] at step
          obtain ⟨edits,owners⟩ := soloRunEdits stand psafe history prior old actions step allowed
          exact ⟨⟨owners,modes.edits edits,(Files.MetaKept.run actions step).actions actions⟩,
            cap.edits edits⟩
        | resume id ans =>
          rw [decision,noSoloResume psafe history prior] at step
          contradiction
        | schedule id =>
          rw [decision] at step
          cases atTask : e.before.external.task? id with
          | none => rw [VM.engine_schedule_absent atTask] at step; contradiction
          | some t =>
            cases (old.owner _ _ atTask).1
            rcases (soloSchedule old modes clean step).1 with eq | eq <;> rw [eq]
            · exact ⟨⟨old,modes,actions⟩,cap⟩
            · exact ⟨⟨⟨old.owner,old.group⟩,modes,actions⟩,cap.of_tables⟩
        | reply ans =>
          rw [decision] at step
          rcases soloReplyCases old modes ordinary clean step allowed with ⟨call,r,found,ran,done_⟩ |
              ⟨t,work,r,sel,row,ex,early,ran,done_⟩
          · have ok := (pending_at_prefix stand history prior call).1
            exact ⟨soloPendingAllowed psafe history prior ⟨old,modes,actions⟩ ordinary call ok ran done_ step allowed,
              soloPendingAllowedCap psafe history prior ⟨old,modes,actions⟩ cap ordinary call ok ran done_ step allowed⟩
          · refine ⟨soloStageReply psafe history prior old modes actions clean sel row ex early ran done_,?_⟩
            have noWait : work.wait = none := by simpa only [ex,SoloMode] using modes run.tid t row
            have changed : r.outcome = .exits ∧ SoloCap run.tid loaded.external.hostFacts r.kernel := by
              rcases early with cleanup | release
              · exact cap.cleanup sel row (fun id t e w f b => ((clean id t f).2.1 e w b).elim) cleanup ran
              · exact cap.release sel row (old.singleton row) ex release noWait
                  (soloTerminalFiles psafe history prior row) ran
            rw [(completeSyscall_exits changed.1 done_).1]
            exact changed.2
  exact walk past history prior (pre := []) rfl (by simp)
    ⟨⟨.atLaunch stand,.atLaunch stand,
      Src.Copies.soloActionsAtLaunch stand⟩,SoloCap.atLaunch stand (launch_sysRawio rfl rfl)⟩

/-- The standalone inputs of `capMmapFloor` (lean-x86): along an admitted standalone prefix
that has not published its exit, the engine task holds no `CAP_SYS_RAWIO` and the DAC floor is
the launch's 4096. -/
theorem soloCapInputs {b req weights run loaded past s st}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (found : s.external.task? run.tid = some st) :
    st.credentials.capabilities.sysRawio = false ∧ s.external.dacMmapMinAddr = .known 4096 := by
  obtain ⟨host,raw⟩ := soloCapAtPrefix launch safe hist live st found
  refine ⟨raw,?_⟩
  have start : loaded.external.dacMmapMinAddr = .known 4096 := by
    obtain ⟨program,choice,_,_,ran⟩ := launch.2.1.loaded
    obtain ⟨interpreter,eq⟩ := VM.load_eq_build program _ _ choice _ ran
    rw [eq]
    rfl
  have same : s.external.dacMmapMinAddr = loaded.external.dacMmapMinAddr := by
    unfold KernelData.dacMmapMinAddr
    rw [host]
  exact same.trans start

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
