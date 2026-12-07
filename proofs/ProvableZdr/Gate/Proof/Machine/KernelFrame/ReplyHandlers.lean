import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Proof.Machine.ChildCensus
import ProvableZdr.Gate.Proof.Machine.ChildReadReply
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem slot_target {s : KernelState} {n : DescriptorNumber} {kind : OpenTarget → Prop}
    (slot : Pid1OptionalDescriptor s n kind) {file : OpenFile}
    (held : descriptorFile? s Spec.Gate.pid1 n = some file) : kind file.target := by
  rcases slot with empty | ⟨other, found, good⟩
  · rw [held] at empty
    cases empty
  · rw [held] at found
    cases found
    exact good

/-- Every descriptor of the task with a pending call names a regular file, a pipe end, a socket or
a driver file: PID 1's by `Pid1Fds`, a child's by `ChildFds`. -/
theorem callerTargets {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) : Transfers.CallerTargets s.external := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  intro table fd entry file tableFound slot opened
  have tableOf : s.external.fileTable? call.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, current, Option.bind_some,
      found] using tableFound
  have held : descriptorFile? s t fd = some file := by
    simp only [descriptorFile?, Option.bind_eq_bind, found, Option.bind_some, tableOf, slot, opened]
  by_cases init : t = Spec.Gate.pid1
  · subst init
    obtain ⟨nsm, sock, model, p3, p4, p5, p6, p7, above⟩ := mi.fds.1
    rcases Nat.lt_or_ge fd 8 with small | large
    · have which : ∀ n : Nat, n < 8 →
          n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by decide
      rcases which fd small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases slot_target nsm held with eq | eq <;> rw [eq]
        · exact .file _
        · exact .driver _
      · obtain ⟨id, eq⟩ := slot_target sock held
        rw [eq]
        exact .socket _
      · rcases slot_target model held with eq | ⟨id, eq⟩ <;> rw [eq]
        · exact .file _
        · exact .pipe _
      · obtain ⟨id, eq⟩ := slot_target p3 held
        rw [eq]
        exact .pipe _
      · obtain ⟨id, eq⟩ := slot_target p4 held
        rw [eq]
        exact .pipe _
      · obtain ⟨id, eq⟩ := slot_target p5 held
        rw [eq]
        exact .pipe _
      · obtain ⟨id, eq⟩ := slot_target p6 held
        rw [eq]
        exact .pipe _
      · obtain ⟨id, eq⟩ := slot_target p7 held
        rw [eq]
        exact .pipe _
    · rw [above fd large] at held
      cases held
  · by_cases engine : childExecutable s t = some 4
    · rcases mi.childFds.engine t fd file init engine held with stdio | ⟨_, target, _⟩
      · rcases stdio with ⟨_, _, id, eq⟩ | ⟨_, _, id, eq⟩ <;> rw [eq] <;> exact .pipe _
      · rcases target with eq | eq <;> rw [eq] <;> exact .file _
    · obtain ⟨keeps, copies⟩ := mi.childFds.gate t call.task table fd entry file init found engine
        tableOf slot opened
      cases flag : entry.closeOnExec
      · rcases keeps flag with ⟨_, _, id, eq⟩ | ⟨_, _, id, eq⟩ <;> rw [eq] <;> exact .pipe _
      · rcases copies flag with ⟨_, eq | ⟨node, eq⟩⟩ | ⟨_, id, eq⟩ | ⟨_, _, id, eq⟩ |
          ⟨_, _, ⟨id, eq⟩, _⟩ <;> rw [eq]
        · exact .file _
        · exact .driver _
        · exact .socket _
        · exact .pipe _
        · exact .pipe _

/-- Only a pipe target can serve an accepted child ioctl. Missing entries and
dangling descriptions are handled by the syscall itself. -/
theorem child_ioctl_pipe {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) (number : Engine.syscallNumber call.entry.context = 16)
    (init : t ≠ pid1) : ∀ table entry file, s.external.currentFileTable? = some table →
      table.descriptors.get? ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some entry →
      s.external.openFiles.openFiles.get? entry.openFileId = some file → ∃ id, file.target = .pipe id := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  intro table entry file tableFound slot opened
  have tableOf : s.external.fileTable? call.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, current, Option.bind_some,
      found] using tableFound
  by_cases engine : childExecutable s t = some 4
  · have args := (mi.childCalls.engine.pending t init call engine).1.args
    rw [number] at args
    have first : (Engine.syscallArguments call.entry.context).arg1 = 1 := by
      have both : (Engine.syscallArguments call.entry.context).arg1 = 1 ∧
          (Engine.syscallArguments call.entry.context).arg2 = Llama2c.TIOCGWINSZ := by
        simpa [Llama2c.argsOk, Llama2c.SYS_open, Llama2c.SYS_read, Llama2c.SYS_write,
          Llama2c.SYS_close, Llama2c.SYS_lseek, Llama2c.SYS_mmap, Llama2c.SYS_mprotect,
          Llama2c.SYS_munmap, Llama2c.SYS_brk, Llama2c.SYS_ioctl] using args
      exact both.1
    rw [first] at slot
    have held : descriptorFile? s t 1 = some file := by
      simp only [descriptorFile?, Option.bind_eq_bind, found, Option.bind_some, tableOf]
      rw [show table.descriptors.get? 1 = some entry from slot]
      exact opened
    rcases mi.childFds.engine t 1 file init engine held with stdio | ⟨bad, _⟩
    · rcases stdio with ⟨bad, _⟩ | ⟨_, _, id, eq⟩
      · cases bad
      · exact ⟨id, eq⟩
    · exact absurd bad (by decide)
  · have listed := (mi.childCalls.gate.pending t init call engine).allowed
    rw [number] at listed
    exact absurd listed (by decide)


/-- The descriptor an `ioctl` names: PID 1's is the NSM device (`Pid1NsmIoctl`) and the engine's
is its standard output, a pipe end; the forked gate copy issues no `ioctl`. -/
theorem ioctlSite {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 16) :
    Transfers.IoctlSite ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
      s.external := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  intro table entry file tableFound slot opened
  by_cases init : t = Spec.Gate.pid1
  · subst init
    obtain ⟨other, otherFound, d, named, target, _⟩ :=
      mi.fds.nsmIoctl.1 call number rfl
    obtain rfl : other = table := Option.some.inj (otherFound.symm.trans tableFound)
    have present := d.descriptorPresent
    rw [named] at present
    have entryEq : d.entry = entry := Option.some.inj (present.symm.trans slot)
    have openedHere := d.openFilePresent
    rw [entryEq] at openedHere
    have fileEq : d.openFile = file := Option.some.inj (openedHere.symm.trans opened)
    exact .inl ⟨2, by rw [← fileEq]; exact target⟩
  · exact .inr (child_ioctl_pipe mi call number init table entry file tableFound slot opened)

/-- The process field records that namespace init has no parent thread. -/
theorem initGroupParent {s} (mi : MachineInv s) :
    ∀ g, s.external.process? .namespaceInit = some g → g.parentThread = none := by
  obtain ⟨_, facts⟩ := mi.procs
  exact facts.initParent

theorem grow_socket (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (sid : SocketId) :
    (StackGrowth.grow k id start count permissions kind).socket? sid = k.socket? sid := by
  unfold StackGrowth.grow
  split <;> rfl

/-- One stage of an exit (`Syscalls.advanceExit`): cleanup, release or notify. The exiting task
is the one child (`procs`), so the stage is `Walk.advance_departs`. -/
theorem childExitDeparts {s answers t task work r}
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r) : Departs s.external r.kernel ∧ Walk.NoRestore r.outcome := by
  obtain ⟨init, initFound, initGroup, initAlive, _⟩ := mi.pid1.pid1Process.task
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain rfl : init = task := Option.some.inj (initFound.symm.trans found)
    simp [Task.exitWork, phase] at initAlive
  obtain ⟨index, facts⟩ := mi.procs
  have group : task.process ≠ .namespaceInit := by
    rw [facts.leaders t task found]
    intro bad
    exact child (congrArg ProcessId.leaderTid bad)
  have member (x : Tid) (tk : Task) (got : s.external.task? x = some tk) : x ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got)
  have only : ∀ other t', other ≠ t → s.external.task? other = some t' →
      other = Spec.Gate.pid1 := by
    intro other t' ne was
    rcases facts.domain.task other (member other t' was) with first | isChild
    · exact first
    · rcases facts.domain.task t (member t task found) with bad | mine
      · exact (child bad).elim
      · exact (ne (Option.some.inj (isChild.trans mine.symm))).elim
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨last, body, kernelEq⟩ := Walk.runOutcome_ok ran
  have result : Departs s.external last.kernel ∧ Walk.NoRestore r.outcome := by
    unfold Syscalls.advanceExit at body
    refine Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun out g => Departs s.external g ∧ Walk.NoRestore out)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), ?_⟩)
      (fun {ctx l v} held stage => ?_) ⟨.refl _, mi.sockets⟩ body
    · exact fun sid sock got => held.2 sid sock (grow_socket g id start count permissions kind sid ▸ got)
    · have tasks (x : Tid) : ctx.kernel.task? x = s.external.task? x := by
        simp only [KernelData.task?, held.1.tasks]
      obtain ⟨⟨departs, quiet⟩, _⟩ := Walk.advance_departs held.2 (held.1.current.trans current)
        ((tasks t).trans found) phase child group
        (fun other t' ne was => by
          have was' : s.external.task? other = some t' := (tasks other) ▸ was
          obtain rfl := only other t' ne was'
          obtain rfl : init = t' := Option.some.inj (initFound.symm.trans was')
          exact ⟨by simp [Task.holdsResources, initAlive],
            (mi.childFds.own t task init child found initFound).symm⟩)
        ⟨Spec.Gate.pid1, init, Ne.symm child, (tasks _).trans initFound⟩
        (fun pid g got => by
          have got' : s.external.process? pid = some g := by
            simpa only [KernelData.process?, held.1.processes] using got
          by_cases isInit : pid = .namespaceInit
          · subst isInit
            rw [initGroupParent mi g got']
            nofun
          · rw [facts.parents pid g got' isInit]
            intro eq
            exact child (Option.some.inj eq).symm)
        stage
      exact ⟨(Departs.of_quiet held.1).trans departs, quiet⟩
  rw [← kernelEq] at result
  exact result

private theorem fsCompare (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFsContextId.ord]

local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [fsCompare] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

open scoped LinuxUserProofs.VM.FileTableOrder in

/-- A task that holds its resources has them: its group, address space, descriptor table and
filesystem context (`KernelData.tasksValid`). -/
theorem task_resources {k : KernelData} (valid : k.tasksValid = true) {tid : Tid}
    {task : Task} (found : k.task? tid = some task) (holds : task.holdsResources = true) :
    (∃ p, k.process? task.process = some p) ∧ (∃ sp, k.space? task.space = some sp) ∧
    (∃ ft, k.fileTable? task.fileTable = some ft) ∧
    ∃ fc, k.fsContext? task.fsContext = some fc := by
  unfold KernelData.tasksValid at valid
  simp only [Bool.and_eq_true] at valid
  obtain ⟨_, each⟩ := valid
  have mem : (tid, task) ∈ k.tasks.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found)
  have fact := List.all_eq_true.mp each (tid, task) mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', holds, Bool.true_eq_false,
    false_or] at fact
  obtain ⟨⟨⟨⟨⟨⟨_, group⟩, ⟨⟨space, table⟩, fsctx⟩⟩, _⟩, _⟩, _⟩, _⟩ := fact
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases got : k.process? task.process with
    | none => rw [got] at group; cases group
    | some p => exact ⟨p, rfl⟩
  · rw [Std.TreeMap.contains_eq_isSome_getElem?] at space
    obtain ⟨sp, got⟩ := Option.isSome_iff_exists.mp space
    exact ⟨sp, by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using got⟩
  · rw [Std.TreeMap.contains_eq_isSome_getElem?] at table
    obtain ⟨ft, got⟩ := Option.isSome_iff_exists.mp table
    exact ⟨ft, by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using got⟩
  · rw [Std.TreeMap.contains_eq_isSome_getElem?] at fsctx
    obtain ⟨fc, got⟩ := Option.isSome_iff_exists.mp fsctx
    exact ⟨fc, by simpa only [KernelData.fsContext?, Std.TreeMap.get?_eq_getElem?] using got⟩

/-- No task is in `Task.Phase.exec`: such a task has a pending `execve` (`KernelData.tasksValid`,
which `procs` carries) and none is pending (`ChildGateCalls.noExec`). -/
theorem noExecPhase {s} (mi : MachineInv s) {t : Tid} {task : Task}
    (found : s.external.task? t = some task) : task.phase ≠ .exec := by
  intro phase
  obtain ⟨index, facts⟩ := mi.procs
  have valid := facts.tasks
  unfold KernelData.tasksValid at valid
  simp only [Bool.and_eq_true] at valid
  have here := List.all_eq_true.mp valid.2 (t, task)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at here
  have pending := here.1.1.1.2
  have absent := Std.TreeMap.contains_of_isEmpty (a := t) mi.childCalls.gate.noExec
  have self : (Task.Phase.exec != Task.Phase.exec) = false := by rfl
  rw [phase, self, absent] at pending
  exact absurd pending (by decide)

/-- A child task is the only task besides PID 1 (`procs`), in a group and with a descriptor
table that are not PID 1's. -/
theorem childApart {s t task} (mi : MachineInv s)
    (found : s.external.task? t = some task) (child : t ≠ Spec.Gate.pid1) :
    task.process ≠ .namespaceInit ∧
    (∀ other t', s.external.task? other = some t' → other = t ∨ other = Spec.Gate.pid1) ∧
    ∃ init, s.external.task? Spec.Gate.pid1 = some init ∧ init.holdsResources = true ∧
      init.fileTable ≠ task.fileTable ∧ init.process ≠ task.process := by
  obtain ⟨init, initFound, initGroup, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨index, facts⟩ := mi.procs
  have group : task.process ≠ .namespaceInit := by
    rw [facts.leaders t task found]
    intro bad
    exact child (congrArg ProcessId.leaderTid bad)
  have member (x : Tid) (tk : Task) (got : s.external.task? x = some tk) : x ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got)
  refine ⟨group, fun other t' was => ?_,
    init, initFound, by simp [Task.holdsResources, initAlive],
      (mi.childFds.own t task init child found initFound).symm,
      fun same => group (same ▸ initGroup)⟩
  rcases facts.domain.task other (member other t' was) with first | isChild
  · exact .inr first
  · rcases facts.domain.task t (member t task found) with bad | mine
    · exact (child bad).elim
    · exact .inl (Option.some.inj (isChild.trans mine.symm))

/-- The caller of a child call is the lone child of `Walk.Lone`: the `procs` field has at most
one task besides PID 1, in a group of its own whose parent is PID 1. -/
theorem loneChild {s t task} (mi : MachineInv s)
    (found : s.external.task? t = some task) (child : t ≠ Spec.Gate.pid1) :
    Walk.Lone s.external t task := by
  obtain ⟨group, alone, init⟩ := childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  refine ⟨child, found, group, alone, init, fun pid g got => ?_⟩
  by_cases isInit : pid = .namespaceInit
  · subst isInit
    rw [initGroupParent mi g got]
    nofun
  · rw [facts.parents pid g got isInit]
    intro eq
    exact child (Option.some.inj eq).symm

/-- `exit_group` (231). PID 1 does not issue it, so the caller is the lone child: its group's
exit is committed and its stages run, in place or one reply at a time. -/
theorem childExitGroupDeparts {s answers t r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Departs s.external r.kernel ∧ Walk.NoRestore r.outcome := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have lone := loneChild mi found child
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  obtain ⟨departs, kept⟩ := Walk.dispatch_rel (R := Departs s.external) (post := Walk.NoRestore)
    (handler := fun raw => LinuxUser.Syscalls.growingStacks
      (LinuxUser.Syscalls.ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (fun body => Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun out g => Departs s.external g ∧ Walk.NoRestore out)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock (grow_socket g id start count permissions kind sid ▸ got)⟩)
      (fun {ctx l v} held stage =>
        lone.exitGroup held.1 held.2 (held.1.current.trans current) stage)
      ⟨.refl _, mi.sockets⟩ body)
    (fun held quiet => held.trans (.of_quiet quiet)) ran
  exact ⟨departs, kept⟩

/-- Coverage's handler frame for `exit_group` (231), as `childHandlerKept` gives it for the
closed and the field-level numbers. -/
theorem exitGroupKept {s answers t r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
      Walk.NoRestore r.outcome := by
  obtain ⟨departs, quiet⟩ := childExitGroupDeparts mi call number ran
  exact ⟨departs.kept, departs.ready
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions), quiet⟩

/-- Coverage's handler frame for `open` (2), whoever the caller is. -/
theorem openKept {s answers t r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
      Walk.NoRestore r.outcome := by
  rw [number] at ran
  obtain ⟨⟨saved, ready⟩, quiet⟩ := Opens.kept
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) ran
  exact ⟨saved, ready, quiet⟩

/-- Coverage's handler frame for `fork` (57): the new task is not PID 1, whose task and selection
are as they were. -/
theorem forkKept {s answers t r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (pending : s.external.pendingSyscall? t = some call)
    (number : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
      Walk.NoRestore r.outcome := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have isInit : t = Spec.Gate.pid1 := by
    refine Classical.byContradiction (fun child => ?_)
    have listed := mi.childCalls.pending_number child call
    rw [number] at listed
    exact absurd listed (by decide)
  subst isInit
  obtain ⟨index, facts⟩ := mi.procs
  obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain rfl : init = call.task := Option.some.inj (initFound.symm.trans found)
  obtain ⟨⟨proc, procOf⟩, ⟨parent, spaceOf⟩, ⟨files, tableOf⟩, ⟨fs, fsOf⟩⟩ :=
    task_resources facts.tasks found (by simp [Task.holdsResources, initAlive])
  have currentTask : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?, current, found]
  rw [number] at ran
  obtain ⟨⟨saved, readyAfter⟩, quiet⟩ := Walk.dispatch_rel
    (R := fun g => Coverage.Kept s.external g ∧ Files.DeliveryReady g)
    (post := Walk.NoRestore)
    (handler := LinuxUser.Syscalls.Handler.returning fun _ => LinuxUser.Syscalls.Fork.execute) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      refine ⟨?_, good⟩
      rcases Forks.fork_run
          (c := { kernel := s.external, answers := answers, cpu := Engine.cpuInfo P })
          current currentTask phase
          (by unfold KernelData.currentProcess?; rw [currentTask]; exact procOf)
          (by unfold KernelData.currentSpace?; rw [currentTask]; exact spaceOf)
          (by unfold KernelData.currentFileTable?; rw [currentTask]; exact tableOf)
          (fs := fs) (by unfold KernelData.currentFsContext?; rw [currentTask]; exact fsOf)
          inner with
        same | ⟨n, child, group, made⟩
      · rw [same]
        exact ⟨.refl _, ready⟩
      · refine ⟨⟨fun new now => ?_, fun selected => made.current ▸ selected⟩,
          Forks.ready made ready found procOf⟩
        -- The fork settles PID 1's row (`forkSettled`, lean-x86), which keeps its phase.
        obtain ⟨old, was, eq⟩ := forkSettled_found made.task?_pid1 now
        have phase : new.phase = old.phase := (congrArg Task.phase eq :)
        exact ⟨old, was, by rw [phase]; exact .refl _⟩)
    (fun held quiet => ⟨held.1.trans quiet.covered, (Handled.of_quiet quiet).ready held.2⟩) ran
  exact ⟨saved, readyAfter, quiet⟩

/-- `execve` (59). Neither PID 1 nor the engine issues it, so the caller is the lone forked gate
copy, the only thread of its group: the call fails in place, ends the task, or installs the new
image, and no outcome restores a saved context. -/
theorem childExecveFilesFilters {s answers t r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (Fields s r.kernel ∧ Coverage.Kept s.external r.kernel ∧ FilesKept s.external r.kernel ∧ Execs.EmptyFilters r.kernel) ∧
      ∀ context fp, r.outcome ≠ .restores context fp := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ := childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  obtain ⟨_, _, ⟨files, tableOf⟩, _⟩ := task_resources facts.tasks initFound holds
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have start : Fields s s.external :=
    ⟨mi.childCalls.gate, mi.childFds.toChildFdTables, mi.childCalls.rseq, ready⟩
  have gateClass : childExecutable s t ≠ some 4 := by
    intro engine
    have listed := (mi.childCalls.engine.pending t child call engine).1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have leader : call.task.process.leaderTid = t := by
    rw [facts.leaders t call.task found]
    rfl
  rw [number] at ran
  exact Walk.dispatch_rel (R := fun g => Fields s g ∧ Coverage.Kept s.external g ∧ FilesKept s.external g ∧ Execs.EmptyFilters g)
    (post := fun out => ∀ context fp, out ≠ .restores context fp)
    (handler := fun raw => LinuxUser.Syscalls.growingStacks
      (LinuxUser.Syscalls.Execve.execute raw)) rfl
    (fun body => Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun out g => (Fields s g ∧ Coverage.Kept s.external g ∧ FilesKept s.external g ∧ Execs.EmptyFilters g) ∧
        ∀ context fp, out ≠ .restores context fp)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock (grow_socket g id start count permissions kind sid ▸ got)⟩)
      (fun {ctx l v} held stage => by
        obtain ⟨quiet, sockets⟩ := held
        have lookup : ∀ x, ctx.kernel.task? x = s.external.task? x := fun x => by
          simp only [KernelData.task?, quiet.tasks]
        suffices h : (Fields s l.kernel ∧ Coverage.Kept s.external l.kernel ∧
            FilesKept s.external l.kernel ∧ (Execs.EmptyFilters ctx.kernel → Execs.EmptyFilters l.kernel)) ∧
            ∀ context fp, v ≠ .restores context fp by
          obtain ⟨⟨fields, kept, files, filters⟩, outcome⟩ := h
          exact ⟨⟨fields, kept, files, filters (Execs.filters_of_rows (.same quiet.tasks) mi.seccomp)⟩, outcome⟩
        refine Execs.execute_files_filters (init := init) (start.handled (.of_quiet quiet)) quiet.covered
          quiet.files sockets (quiet.current.trans current) ((lookup t).trans found) child leader
          (fun other t' got => alone other t' ((lookup other).symm.trans got))
          (fun other t' got same => ?_) ((lookup _).trans initFound) apart holds differs ?_ ?_
          rfl stage
        · rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
          · exact mine
          · subst isInit
            obtain rfl : init = t' :=
              Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
            exact (apart same).elim
        · rw [show ctx.kernel.fileTable? init.fileTable = s.external.fileTable? init.fileTable
            from by simp only [KernelData.fileTable?, quiet.tables], tableOf]
          rfl
        · intro bad
          apply gateClass
          simp only [childExecutable, lookup, found, Option.bind_some] at bad ⊢
          rw [← quiet.exe]
          exact bad)
      ⟨.refl _, mi.sockets⟩ body)
    (fun held quiet => ⟨held.1.handled (.of_quiet quiet), held.2.1.trans quiet.covered,
      held.2.2.1.trans quiet.files, Execs.filters_of_rows (.same quiet.tasks) held.2.2.2⟩) ran

theorem childExecveFiles {s answers t r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (Fields s r.kernel ∧ Coverage.Kept s.external r.kernel ∧ FilesKept s.external r.kernel) ∧
      ∀ context fp, r.outcome ≠ .restores context fp := by
  obtain ⟨⟨fields, kept, files, _⟩, outcome⟩ := childExecveFilesFilters mi call number ran
  exact ⟨⟨fields, kept, files⟩, outcome⟩

theorem childExecveRun {s answers t r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (Fields s r.kernel ∧ Coverage.Kept s.external r.kernel) ∧
      ∀ context fp, r.outcome ≠ .restores context fp := by
  obtain ⟨⟨fields, kept, _⟩, noRestore⟩ := childExecveFiles mi call number ran
  exact ⟨⟨fields, kept⟩, noRestore⟩

/-- Coverage's handler frame for `execve` (59). Its successful outcome is `.executes`, so the
outcome clause is the restore half of `Walk.NoRestore` only. -/
theorem execveKept {s answers t r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
      ∀ context fp, r.outcome ≠ .restores context fp := by
  obtain ⟨⟨fields, saved⟩, kept⟩ := childExecveRun mi call number ran
  exact ⟨saved, fields.ready, kept⟩

/-- Coverage's `Pid1Phase.handler_kept` for the 26 proved numbers (`closedReplyNumbers` and
`fieldReplyNumbers`): the handler keeps `Coverage.Kept`, leaves the kernel ready for default
delivery, restores no signal frame and does not end in `execve`'s outcome. `Handled.kept`'s
`NotFork` premise holds because 57 is not among these numbers. -/
theorem childHandlerKept {s answers t r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (proved : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers ∨
      (Engine.syscallNumber call.entry.context).toNat ∈ fieldReplyNumbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
      Walk.NoRestore r.outcome := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨current, was, pending⟩ := pendingSyscall_lookup call
  have plain : ∀ {n : Nat}, (Engine.syscallNumber call.entry.context).toNat = n → n ≠ 57 →
      NotFork s.external := by
    intro n number other task entry selected found phase fork
    obtain rfl : t = Spec.Gate.pid1 := Option.some.inj (current.symm.trans selected)
    obtain rfl : call.task = task := Option.some.inj (was.symm.trans found)
    obtain rfl : call.entry = entry := by
      have same := pending.symm.trans phase
      injection same
    exact other (number.symm.trans fork)
  rcases proved with closed | fields
  · obtain ⟨handled, kept⟩ := Handlers.closed ready mi.sockets (callerTargets mi call)
      (ioctlSite mi call) closed ran
    refine ⟨handled.kept (plain rfl ?_), handled.ready ready, kept⟩
    intro fork
    rw [fork] at closed
    exact absurd closed (by decide)
  · rcases List.mem_cons.mp fields with dup | fields
    · have number := BitVec.eq_of_toNat_eq (y := 33#64) dup
      rw [number] at ran
      obtain ⟨kept, out⟩ := Handlers.dup2_kept mi.sockets ran
      exact ⟨kept.1, kept.2 ready, out⟩
    rcases List.mem_cons.mp fields with sock | fields
    · have number := BitVec.eq_of_toNat_eq (y := 41#64) sock
      have notFork := plain sock (by decide)
      rw [number] at ran
      obtain ⟨kept, out⟩ := Handlers.socket_kept notFork ran
      exact ⟨kept.1, kept.2 ready, out⟩
    rcases List.mem_cons.mp fields with arch | fields
    · have number := BitVec.eq_of_toNat_eq (y := 158#64) arch
      have init : t ≠ Spec.Gate.pid1 := by
        rintro rfl
        obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending was pending
        have listed := registers.1.allowed
        rw [number] at listed
        exact absurd listed (by decide)
      rw [number] at ran
      obtain ⟨kept, out⟩ := Handlers.arch_prctl_kept current init ran
      exact ⟨kept.1, kept.2 ready, out⟩
    · have number : Engine.syscallNumber call.entry.context = 293 :=
        BitVec.eq_of_toNat_eq (by simpa using fields)
      rw [number] at ran
      obtain ⟨kept, out⟩ := Handlers.pipe2_kept ran
      exact ⟨kept.1, kept.2 ready, out⟩

/-- Coverage's `Pid1Phase.handler_kept`, for every pending call: all thirty reply numbers. The
outcome of `execve` (59) is `.executes`, and PID 1 does not issue it. -/
theorem handlerKept {s answers t r} (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external t}
    (pending : s.external.pendingSyscall? t = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
        ∀ context fp, r.outcome ≠ .restores context fp) ∧
      (t = Spec.Gate.pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack) := by
  have census : (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
    by_cases init : t = Spec.Gate.pid1
    · subst init
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
      exact pid1_reply_census _ registers.1.allowed
    · exact child_reply_census _ (mi.childCalls.pending_number init call)
  have plain : (Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
      Walk.NoRestore r.outcome) →
      (Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
        ∀ context fp, r.outcome ≠ .restores context fp) ∧
      (t = Spec.Gate.pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack) :=
    fun ⟨kept, ready, quiet⟩ => ⟨⟨kept, ready, quiet.1⟩, fun _ => quiet.2⟩
  rcases child_reply_census_split _ census with closed | fields | remaining
  · exact plain (childHandlerKept mi call (.inl closed) ran)
  · exact plain (childHandlerKept mi call (.inr fields) ran)
  · have split : (Engine.syscallNumber call.entry.context).toNat = 2 ∨
        (Engine.syscallNumber call.entry.context).toNat = 59 ∨
        (Engine.syscallNumber call.entry.context).toNat = 57 ∨
        (Engine.syscallNumber call.entry.context).toNat = 231 := by
      simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at remaining ⊢
      omega
    rcases split with opens | exec | fork | group
    · exact plain (openKept mi call (BitVec.eq_of_toNat_eq opens) ran)
    · have number : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq exec
      refine ⟨execveKept mi call number ran, fun init => ?_⟩
      subst init
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
      have listed := registers.1.allowed
      rw [number] at listed
      exact absurd listed (by decide)
    · exact plain (forkKept mi call pending (BitVec.eq_of_toNat_eq fork) ran)
    · exact plain (exitGroupKept mi call (BitVec.eq_of_toNat_eq group) ran)

/-- Reply leaf, `arch_prctl` (158): only the engine issues it, and the gate half of `ChildCalls`
reads no saved entry of the engine. -/
theorem childArchEffect {s answers t r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have init : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have engine : childExecutable s t = some 4 := by
    refine Classical.byContradiction (fun gate => ?_)
    have listed := (mi.childCalls.gate.pending t init call gate).allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  obtain ⟨fields, kept⟩ := Handlers.arch_prctl mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq ready
    current init
    engine ran
  exact fields.reply kept

end ProvableZdr.Gate.Proof.KernelFrame
