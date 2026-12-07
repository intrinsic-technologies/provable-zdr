import ProvableZdr.Gate.Proof.Machine.Extra.CallerEdit
import ProvableZdr.Gate.Contracts.CallSetup.ForkDispatch
import ProvableZdr.Gate.Proof.MachineProcs

/-! PID 1's fork reply. The child row is parked on the parent's saved entry, owns a
fresh process row with the parent's signal actions and shares the parent's open
files. Before the fork PID 1 is the only task, so no wait is blocked afterwards. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

namespace ForkReply

local macro "fork_reduce " run:ident : tactic =>
  `(tactic|
    (simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      getCurrent,readAnswer,setKernel,pure,StateT.pure,Except.pure,bind,StateT.bind,Except.bind,
      StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,StateT.get,StateT.set,
      StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,throw,throwThe,MonadExceptOf.throw,StateT.lift,Function.comp_apply, *] at $run:ident <;> try contradiction))

/-- Reading the clone's choice keeps the kernel. It is a failure, or the creation of the TID the
first answer names (lean-x86). -/
private theorem clone_choice_read_cases {kernel : KernelData} {arguments : Clone.Arguments}
    {files : FileTable} {kc : KernelData} {answers : List Answer} {events : List Event}
    {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}
    {c : Clone.Choice kernel arguments files} {ctx' : Context}
    (read : Clone.Choice.read kernel arguments files ⟨kc, answers, events, growths, cpu⟩ =
      .ok (c, ctx')) :
    ctx'.kernel = kc ∧ ((∃ err allowed, c = .failed err allowed) ∨
      ∃ id rest valid unused copied, answers = .value id :: rest ∧
        c = .created ⟨id⟩ valid unused copied) := by
  rcases answers with _ | ⟨a, rest⟩
  · simp [Clone.Choice.read, readAnswer, noAnswerLeft, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
  · cases a
    all_goals first
      | (obtain ⟨rfl, valid, unused, copied, rfl⟩ := clone_choice_read_value read
         exact ⟨rfl, .inr ⟨_, rest, valid, unused, copied, rfl, rfl⟩⟩)
      | (simp [Clone.Choice.read, readAnswer, noAnswerLeft, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, throw, throwThe,
          MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
         repeat' (first
           | (simp only [StateT.pure, pure, Except.pure, StateT.lift, StateT.bind, bind, Except.bind,
               StateT.get, get, getThe, MonadStateOf.get, throw, throwThe, MonadExceptOf.throw,
               Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, noAnswerLeft] at read)
           | (split at read))
         all_goals (obtain ⟨rfl, rfl⟩ := read; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩))

/-- On a completed fork, an error leaves the kernel intact. An allocation
carries the exact fresh PID, resources and raw return used by the parent-frame proof. -/
theorem raw_cases {k : KernelData} {answers cpu v last} {parent : Task} {entry : SyscallEntry}
    (current : k.current = some pid1) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry)
    (raw : Fork.execute.run {kernel := k,answers,cpu} = .ok (v,last)) :
    last.kernel = k ∨
      ∃ id rest proc space files fs, answers = .value id :: rest ∧ v = BitVec.ofNat 64 id ∧
        1 < id ∧ id < pidMaxLimit ∧ k.pidInUse ⟨id⟩ = false ∧
        k.currentProcess? = some proc ∧ k.currentSpace? = some space ∧
        k.currentFileTable? = some files ∧ k.currentFsContext? = some fs ∧
        k.driverLeavesUnspecified .fork = false := by
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at raw
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute,fork,flag,flags,stack,
    Bool.false_and,Bool.true_and,Bool.or_false,Bool.not_false,Bool.false_eq_true,↓reduceIte] at raw
  cases proc : k.currentProcess? with
  | none => fork_reduce raw
  | some p =>
    cases vm : k.currentSpace? with
    | none => fork_reduce raw
    | some sp =>
      cases driver : k.driverLeavesUnspecified .fork with
      | true => fork_reduce raw
      | false =>
        cases files : k.currentFileTable? with
        | none => fork_reduce raw
        | some ft =>
          cases fs : k.currentFsContext? with
          | none => fork_reduce raw
          | some fsc =>
            fork_reduce raw
            -- lean-x86: the TID or the failure comes from `Clone.Choice.read`.
            split at raw
            · contradiction
            rename_i r read
            obtain ⟨choice, ctx⟩ := r
            obtain ⟨kept, failed | ⟨id, rest, valid, unused, copied, rfl, rfl⟩⟩ :=
              clone_choice_read_cases read
            · obtain ⟨err, allowed, rfl⟩ := failed
              fork_reduce raw
              first
                | (obtain ⟨-, rfl⟩ := raw; exact .inl kept)
                | (subst raw; exact .inl kept)
                | exact .inl (by simp_all)
            · fork_reduce raw
              obtain ⟨value,_⟩ := raw
              exact .inr ⟨id,rest,p,sp,ft,fsc,rfl,value.symm,valid.1,valid.2,unused,rfl,rfl,rfl,rfl,rfl⟩

/-- Recover the fork handler invocation behind the successful dispatch on this edge. -/
theorem completed_raw {k args answers cpu r}
    (dispatch : Syscalls.execute k 57 args answers cpu = .ok r) :
    ∃ value last, Fork.execute.run {kernel := k,answers,cpu} = .ok (value,last) := by
  let ctx : Context := {kernel := k,answers,cpu}
  cases raw : Fork.execute.run ctx with
  | ok pair => exact ⟨pair.1,pair.2,rfl⟩
  | error err =>
    have body : (Outcome.returns <$> Fork.execute).run ctx = .error err := by
      change (Fork.execute ctx).map (fun x => (Outcome.returns x.1,x.2)) = _
      change Fork.execute ctx = _ at raw
      rw [raw]
      rfl
    have fail : (withDriverReleaseOnReturn (Outcome.returns <$> Fork.execute)).run ctx = .error err := by
      unfold withDriverReleaseOnReturn
      rw [StateT.run_bind,body]
      rfl
    have site : catalog.lookup (57 : BitVec 64) = some (Handler.returning fun _ => Fork.execute) := rfl
    unfold Syscalls.execute at dispatch
    rw [site] at dispatch
    change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Fork.execute)) cpu = _ at dispatch
    simp [runOutcome,ctx,fail,bind,Except.bind] at dispatch


/-- The successful fork's kernel: the source tables, one parked child row on the
parent's entry and its new process row. Descriptions, sockets and pipes are shared.
On lean-x86 `copy_process` also clears the caller's `PF_NPROC_EXCEEDED`
(`credentials.processLimitFlag`), so PID 1's row is `forkSettled` of its old row (as in `Procs.ForkRows`). -/
theorem shape {k : KernelData} {entry : SyscallEntry} {parent : Task}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some pid1) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit)
    (fresh : k.pidInUse ⟨id⟩ = false) (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    ∃ child : Task, ∃ group : Process,
      last.kernel.tasks = (k.tasks.modify pid1 forkSettled).insert ⟨id⟩ child ∧
      last.kernel.processes = k.processes.insert (⟨id⟩ : Tid).toProcessId group ∧
      last.kernel.current = k.current ∧ last.kernel.openFiles = k.openFiles ∧
      last.kernel.sockets = k.sockets ∧ last.kernel.pipes = k.pipes ∧
      last.kernel.nextPidIdentity = k.nextPidIdentity ∧ last.kernel.hostFacts = k.hostFacts ∧
      last.kernel.drivers.kvm = k.drivers.kvm ∧
      child.phase = .parked (entry.complete 0) ∧ child.pendingSignals = [] ∧ child.robustHead = 0 ∧
      child.process = (⟨id⟩ : Tid).toProcessId ∧ child.rseq = parent.rseq ∧
      group.sharedPending = [] ∧ group.signalActions = proc.signalActions := by
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at ran
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute, fork, flag, flags, stack,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at ran
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,readAnswer,setKernel,
    task,phase,process,vm,table,context,cur,spec,Nat.not_le_of_gt lo,Nat.not_le_of_gt hi,
    fresh,pure,StateT.pure,Except.pure,bind,StateT.bind,Except.bind,StateT.run, get, MonadStateOf.get, set, modify,
    modifyGet, getThe,  StateT.get, StateT.set, StateT.modifyGet, MonadStateOf.modifyGet, MonadStateOf.set] at ran
  -- lean-x86: the TID comes from `Clone.Choice.read`.
  split at ran
  · contradiction
  rename_i r read
  obtain ⟨choice, ctx⟩ := r
  obtain ⟨rfl, valid, unused, copied, rfl⟩ := clone_choice_read_value read
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,readAnswer,setKernel,
    task,phase,process,vm,table,context,cur,spec,
    fresh,pure,StateT.pure,Except.pure,bind,StateT.bind,Except.bind,StateT.run, get, MonadStateOf.get, set, modify,
    modifyGet, getThe,  StateT.get, StateT.set, StateT.modifyGet, MonadStateOf.modifyGet, MonadStateOf.set] at ran
  obtain rfl := ran
  exact ⟨_,_,rfl,rfl,cur.symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The stop field when the target has no blocked task, so no wait arguments are transported. -/
theorem stop_of_unblocked {h history s u} (stop : KernelStop h s)
    (files : u.external.openFiles = s.external.openFiles) (sockets : u.external.sockets = s.external.sockets)
    (ident : u.external.nextPidIdentity = s.external.nextPidIdentity) (usable : usableFiles u.external)
    (rows : ∀ id t, u.external.task? id = some t → Row s.external id t)
    (signals : ∀ id t p, u.external.task? id = some t → u.external.process? t.process = some p →
      ∀ info : Signal.Info, info ∈ t.pendingSignals ∨ info ∈ p.sharedPending → Signal.defaultAction info.number ≠ .stop)
    (unblocked : ∀ id t e w, u.external.task? id = some t → t.phase ≠ .blocked e w)
    (debug : ∀ id r, taskResume? u id = some r → Machine.debugPending (r.ctx.installUser u) = false)
    (issue : ∀ id t e, u.external.task? id = some t → entryOf t.phase = some e → issued history id e) :
    KernelStop history u := by
  refine ⟨debug, issue, usable, ⟨?_, ?_⟩, ?_, ?_, signals, ?_, by
    simpa only [SocketOwnership, SocketIdsBelowNext, KernelData.socket?, files,sockets] using stop.ownership⟩
  · apply List.all_eq_true.mpr
    rintro ⟨id, t⟩ member
    have row : u.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    cases held : t.heldWait with
    | none => simp [held]
    | some w =>
      have valid := ((rows id t row).held _ held).2
      cases w with
      | socket sw =>
        have v : s.external.sockets.socketWaitValid s.external.openFiles s.external.nextPidIdentity sw = true := valid
        simp_all
      | _ => simp_all
  · simpa only [socketErrors, KernelData.socket?, sockets] using stop.sockets.2
  · intro id t w row held
    simpa only [retainedFile, files] using ((rows id t row).held _ held).1
  · intro id t e w row blocked _
    exact (unblocked id t e w row blocked).elim
  · intro id t row
    exact ⟨(rows id t row).robust, (rows id t row).store⟩

end ForkReply

/-- Clearing the caller's `PF_NPROC_EXCEEDED` flag (`forkSettled`) keeps its row: `Row` reads no
credentials. -/
private theorem settledRow {b : KernelData} {x : Tid} {t : Task} (r : Row b x t) :
    Row b x (forkSettled t) :=
  ⟨r.held, r.robust, r.store, r.start, r.blocked⟩

/-- PID 1's fork reply. An error return keeps the kernel. A new child is parked on
PID 1's saved entry in a fresh process with PID 1's signal actions; it shares PID 1's
descriptions and holds no wait. -/
theorem fork_reply_step {h s w u answers es r} (inv : Invariant installed h s w) (stop : KernelStop h s)
    (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have found : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have task : s.external.currentTask? = some call.task := by
    simpa [KernelData.currentTask?,call.selected] using found
  have phase : call.task.phase = .syscall call.entry := by
    have seen : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?]
  obtain ⟨v,last,raw⟩ := ForkReply.completed_raw ran
  rcases ForkReply.raw_cases call.selected task phase raw with same |
    ⟨id,rest,proc,space,files,fs,rfl,rfl,lo,hi,fresh,process,vm,table,context,spec⟩
  · have clean : VM.NoKvm last.kernel := same.symm ▸ inv.endpoint.noKvm
    have present : last.kernel.currentTask?.isSome = true := by simp [same,task]
    obtain ⟨out,kernel⟩ := CallSetup.fork_dispatch_kernel raw clean present ran
    obtain ⟨outcome,k,events⟩ := r
    change outcome = _ at out
    change k = last.kernel at kernel
    subst out
    rw [same] at kernel
    subst kernel
    exact caller_frame_return_at inv stop mi noStart call.selected found phase (TaskEdit.refl _) .refl rfl
      (fun id => by
        rw [task?_setTask]
        split
        · rename_i eq; subst eq; exact found
        · rfl)
      (GroupsKept.refl _) (fun _ => rfl) (fun _ _ _ _ _ _ _ => rfl) done_
  obtain ⟨child,group,tasks,procs,cur',files',sockets',pipes',ident',host',kvm',cphase,cpend,crobust,cproc,crseq,gpend,gacts⟩ :=
    ForkReply.shape call.selected task phase process vm table context spec id lo hi fresh rest _ raw
  have newTask : (⟨id⟩ : Tid) ≠ pid1 := by
    intro eq
    have : id = 1 := congrArg Tid.val eq
    omega
  have taskAt (x : Tid) : last.kernel.task? x = if (⟨id⟩ : Tid) = x then some child
      else if pid1 = x then (s.external.task? x).map forkSettled else s.external.task? x := by
    have := task?_setTask (s.external.modifyTask pid1 forkSettled) ⟨id⟩ x child
    simp only [KernelData.task?, KernelData.setTask, KernelData.modifyTask] at this ⊢
    rw [tasks, this]
    split
    · rfl
    · exact Procs.task?_modifyTask s.external pid1 x forkSettled
  have procAt (pid : ProcessId) : last.kernel.process? pid =
      if (⟨id⟩ : Tid).toProcessId = pid then some group else s.external.process? pid := by
    simp [KernelData.process?, procs, Std.TreeMap.getElem?_insert]
  have parentAt : last.kernel.task? pid1 = some (forkSettled call.task) := by
    rw [taskAt]; simp [newTask, found]
  have clean : VM.NoKvm last.kernel :=
    ⟨by rw [files']; exact inv.endpoint.noKvm.files, by rw [kvm']; exact inv.endpoint.noKvm.vms⟩
  have present : last.kernel.currentTask?.isSome = true := by
    simp [KernelData.currentTask?, cur', call.selected, parentAt]
  obtain ⟨out,kernel⟩ := CallSetup.fork_dispatch_kernel raw clean present ran
  obtain ⟨outcome,k,events⟩ := r
  change outcome = _ at out
  change k = last.kernel at kernel
  subst out
  subst kernel
  obtain ⟨child0,procs0⟩ := mi.procs
  have domain := Procs.before_fork procs0 pending number
  have soleS : ∀ x t, s.external.task? x = some t → x = pid1 := by
    intro x t row
    have mem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
    rcases domain.task x mem with me | none_
    · exact me
    · cases none_
  have procS : s.external.process? call.task.process = some proc := by
    simpa [KernelData.currentProcess?, task] using process
  have kCurrent : last.kernel.current = some pid1 := cur'.trans call.selected
  obtain ⟨ref,pendingK,taskEq,entryEq⟩ := pendingSyscall?_of kCurrent parentAt phase
  let next := Engine.resumeSyscall {s with external := last.kernel} ref
    (Engine.returnFromSyscall ref.entry (BitVec.ofNat 64 id))
  let active := {ref.task with phase := Task.Phase.user}
  have row : next.external.task? pid1 = some active := by
    simp [next,active,Engine.resumeSyscall,task?_setTask]
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true] at done_
  -- `completeSyscall`: a returned restart code is one of two gaps.
  split at done_
  · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  simp only [pendingK] at done_
  change Engine.deliverSignals P next pid1 events = .next u es at done_
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have actions : Files.defaultActions last.kernel := by
    intro pid p hit sig
    rw [procAt] at hit
    split at hit
    · cases hit
      have := ready.actions _ proc procS sig
      simpa only [Process.action, gacts] using this
    · exact ready.actions pid p hit sig
  have live : Files.DeliveryReady next.external := by
    refine ⟨?_,?_,?_⟩
    · change last.kernel.hostFacts.nestedPidNamespace = _
      rw [host']
      exact ready.root
    · change ((last.kernel.setTask pid1 active).task? pid1).map _ = _
      simpa only [task?_setTask,ite_true,Option.map_some,active,taskEq,found,forkSettled] using ready.init
    · intro pid p hit
      exact actions pid p hit
  have inactive (t : Task) (hit : next.external.task? pid1 = some t) : t.rseq = none := by
    cases Option.some.inj (row.symm.trans hit)
    simpa only [active,taskEq,forkSettled] using mi.childCalls.rseq pid1 call.task found
  have debug : clear call.entry.context := by
    have saved := saved_of_stop stop _ _ found
    rw [phase] at saved
    exact saved
  have init := Resources.initial stop noStart
  have childRow : Row s.external ⟨id⟩ child := by
    refine ⟨?_,crobust,?_,?_,?_⟩
    · simp [Task.heldWait,cphase]
    · simp [Task.exitWork,cphase]
    · simp [cphase]
    · simp [cphase]
  have resK : Resources s.external last.kernel := by
    refine ⟨files',sockets',pipes',ident',?_,?_⟩
    · intro x t hit
      rw [taskAt] at hit
      split at hit
      · rename_i eq
        cases hit
        subst eq
        exact childRow
      split at hit
      · rename_i eq
        subst eq
        rw [found, Option.map_some] at hit
        cases hit
        exact settledRow (init.rows pid1 call.task found)
      · exact init.rows x t hit
    · intro x t p hit group i queued
      rw [taskAt] at hit
      split at hit
      · cases hit
        rw [cproc,procAt] at group
        simp only [ite_true,Option.some.injEq] at group
        subst group
        rw [cpend,gpend] at queued
        simp at queued
      split at hit
      · rename_i eq
        subst eq
        rw [found, Option.map_some] at hit
        cases hit
        rw [procAt] at group
        split at group
        · cases group
          rw [gpend] at queued
          exact init.signals pid1 call.task proc found procS i (.inl (queued.resolve_right (by simp)))
        · exact init.signals pid1 call.task p found group i queued
      · rename_i other
        exact (other (soleS x t hit).symm).elim
  have savedK : saved last.kernel := by
    intro x t hit
    rw [taskAt] at hit
    split at hit
    · cases hit
      rw [cphase]
      exact debug
    split at hit
    · rename_i eq
      subst eq
      rw [found, Option.map_some] at hit
      cases hit
      exact saved_of_stop stop pid1 call.task found
    · exact saved_of_stop stop x t hit
  have refRow : Row s.external pid1 ref.task := by
    rw [taskEq]
    exact settledRow (init.rows pid1 call.task found)
  have after : Resources s.external next.external :=
    resK.set pid1 parentAt (refRow.active .user (.inl rfl)) (by simp [taskEq]) (by simp [taskEq])
  have initial : ScheduleState s.external next.external := ⟨after,saved_set savedK pid1 active True.intro⟩
  have final := initial.delivery live inactive done_
  have kept := ChildKept.default_delivery live done_
  have clearU : Machine.debugPending u = false := by
    apply (delivery_debug live done_).trans
    change Machine.debugPending ((Engine.returnFromSyscall ref.entry (BitVec.ofNat 64 id)).installUser
      {s with external := last.kernel}) = false
    change SavedDebug.clear ref.entry.context
    rw [entryEq]
    exact debug
  apply ForkReply.stop_of_unblocked stop final.resources.files final.resources.sockets final.resources.ident
    (by simpa only [usableFiles,KernelData.pipe?,KernelData.socket?,final.resources.files,final.resources.pipes,
      final.resources.sockets] using stop.files)
    final.resources.rows final.resources.signals ?_ (debug_of_saved final.saved (fun _ _ _ _ _ => clearU))
  · intro x t e target savedEntry
    obtain ⟨before,atNext,frame⟩ := kept.tasks x t target
    have was := saved_entry frame savedEntry
    by_cases isP : x = pid1
    · subst isP
      cases Option.some.inj (row.symm.trans atNext)
      cases was
    · have nextAt : next.external.task? x = last.kernel.task? x := by
        change (last.kernel.setTask pid1 active).task? x = _
        rw [task?_setTask]
        simp [Ne.symm isP]
      rw [nextAt,taskAt] at atNext
      split at atNext
      · cases atNext
        rw [cphase] at was
        cases was
      split at atNext
      · rename_i eq
        exact (isP eq.symm).elim
      · exact issued_next (stop.issue x before e atNext was) _ ⟨_,atNext,was⟩ ⟨_,target,savedEntry⟩
  · intro x t e w hit blocked
    obtain ⟨old,before,prior,_⟩ := (final.resources.rows x t hit).blocked e w blocked
    have xp := soleS x old before
    subst xp
    cases Option.some.inj (found.symm.trans before)
    rw [phase] at prior
    cases prior

end ProvableZdr.Gate.Proof.Extra.KernelStop
