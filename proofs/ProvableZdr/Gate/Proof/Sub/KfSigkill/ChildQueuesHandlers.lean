import ProvableZdr.Gate.Proof.Sub.KfSigkill.ChildQueuesStep
import ProvableZdr.Gate.Proof.Machine.ProcessClock

/-! # The queue part of every reply handler but PID 1's fork (`handler_q`)

`ExitRanged.handler_ranged`'s catalog split with `QStep` in place of `Ranged`:
* the handlers with a parent `SigStep` (`simple_sig`, `transfer_sig`, `handler_16_sig`, the child's
  `handler_59_sig`, `exit_group_sig`) give `QStep.ofSig`;
* `socket` (41, any arguments) keeps the tables (`Installs.socket_preserves`);
* `clock_gettime` (228, any clock): `ProcessClock.clock_body_of_writes`'s walk, whose CPU-time
  accounting keeps every shared queue (`clock_body_q`);
* PID 1's `kill` (62): `KillQx` (`kill_child_effect_qx`) holds old entries and the unqueued SIGKILL in
  the target group's shared queue, and the wake keeps every private queue (`killQ_q`); no recipient
  fact is needed for the queues;
* `arch_prctl` (158) keeps the kernel or sets the caller's saved entry. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

namespace ChildQueues

theorem QStep.refl {owner : Tid} (k : KernelData) : QStep owner k k := QStep.of_eqs rfl rfl

/-- A row update that keeps the private queue, the mask and the group. -/
theorem QStep.setTask {owner : Tid} {k : KernelData} {q : Tid} {t : Task} (hit : k.task? q = some t)
    (next : Task) (pend : next.pendingSignals = t.pendingSignals) (proc : next.process = t.process)
    (mask : next.blockedSignals = t.blockedSignals := by rfl) :
    QStep owner k (k.setTask q next) where
  pending x t' _ found i mem := .inl ((QueueSub.setTask hit next (fun i m => pend ▸ m) mask).pending x t' found i mem)
  shared pid p _ found i mem := .inl ⟨p, found, mem⟩
  process x t' old found was := by
    rw [LinuxUserProofs.task?_setTask] at found
    split at found
    · rename_i same
      subst same
      cases found
      rw [hit] at was
      cases was
      exact proc
    · rw [found] at was
      cases was
      rfl
  mask x t' old _ found was := (QueueSub.setTask hit next (fun i m => pend ▸ m) mask).mask x t' old found was
  back x h := by
    rw [LinuxUserProofs.task?_setTask] at h
    split at h
    · rename_i same
      subst same
      simp [hit]
    · exact h

/-- A memory, backing or time update keeps the tables. -/
theorem QStep.of_memory {owner : Tid} {k u : KernelData} (frame : Procs.MemoryFrame k u) : QStep owner k u := by
  cases frame
  exact QStep.of_eqs rfl rfl

/-- A group update that keeps the shared queue. -/
theorem QStep.modifyProcess {owner : Tid} (k : KernelData) (pid : ProcessId) (g : Process → Process)
    (shared : ∀ p, (g p).sharedPending = p.sharedPending) : QStep owner k (k.modifyProcess pid g) where
  pending q t _ found i mem := .inl ⟨t, found, mem⟩
  shared x p _ found i mem :=
    .inl ((QueueSub.modifyProcess k pid g (fun p i m => (shared p) ▸ m)).shared x p found i mem)
  process q t old found was := by
    have found' : k.task? q = some t := found
    rw [found'] at was
    cases was
    rfl
  mask q t old _ found was := by
    have found' : k.task? q = some t := found
    rw [found'] at was
    cases was
    rfl
  back q h := h

/-! ## Dispatch -/

/-- A body's `QStep` through the catalog dispatch and the driver sweep (`sig_dispatch`). -/
theorem q_dispatch {owner : Tid} {k : KernelData} {nr : BitVec 64} {raw answers cpu result}
    {handler : Handler} (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      QStep owner k last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : QStep owner k result.kernel :=
  (Walk.dispatch_rel (R := QStep owner k) (post := fun _ => True) which (fun ran => ⟨body ran, trivial⟩)
    (fun old quiet => old.trans (QStep.of_eqs quiet.tasks quiet.processes)) done).1

theorem q_returning {owner : Tid} {k : KernelData} {nr raw answers cpu r}
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out, last) →
      QStep owner k last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : QStep owner k r.kernel := by
  apply q_dispatch which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := returning_run run
  exact body accepted

/-! ## `socket`, `clock_gettime`, `kill` -/

/-- `socket` (41), any arguments: a reservation or an installed description keeps the tables. -/
theorem socket_q {owner : Tid} {k : KernelData} {raw answers cpu r}
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : QStep owner k r.kernel :=
  q_returning (fun a => Socket.Create.execute (.decode a)) rfl
    (fun run => Installs.socket_preserves (QStep owner k) (fun _ _ _ h => h.trans (QStep.of_eqs rfl rfl))
      (fun _ _ _ _ _ _ _ h => h.trans (QStep.of_eqs rfl rfl)) _ (QStep.refl k) run) ran

section Clock
open Files.WriteActions.KernelKeeps

/-- Copy of `Procs.read_clock` (private, `Machine/ProcessClock.lean`). -/
private theorem read_clock_q (id : Nat) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
  have proc : Walk.Reads getProcess := by unfold getProcess; repeat' reads_step
  repeat' first | with_reducible exact proc | with_reducible exact Walk.Reads.current | with_reducible exact Walk.Reads.task | reads_step

/-- Copy of `Procs.clock_body_of_writes` whose accounting premise asks for the shared queue
instead of `ProcStaged`. -/
theorem clock_body_q {property : KernelData → Prop} (args : Time.ClockGettime.Arguments)
    (readTime : ∀ clock, Files.WriteActions.KernelKeeps property (Time.readTime clock))
    (write : ∀ addr bytes full, Files.WriteActions.KernelKeeps property (writeUserBytes addr bytes full))
    (account : ∀ {k} pid f, property k → (∀ p, (f p).sharedPending = p.sharedPending) →
      property (k.modifyProcess pid f))
    (sample : ∀ v : Option Nat, Files.WriteActions.KernelKeeps property
      (modifyCurrentTask fun t => {t with processCpuSample := v})) :
    Files.WriteActions.KernelKeeps property (Time.ClockGettime.execute args) := by
  have clockRead (id : Nat) : Files.WriteActions.KernelKeeps property
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    fun h ran => read_clock_q id ran ▸ h
  have accounting (pid : ProcessId) (f : Process → Process)
      (shared : ∀ p, (f p).sharedPending = p.sharedPending) :
      Files.WriteActions.KernelKeeps property (modifyKernel fun k => k.modifyProcess pid f) := by
    rintro _ _ _ h ⟨⟩; exact account _ _ h shared
  have choice (clock : Clock) : Files.WriteActions.KernelKeeps property (Time.ClockGettime.Choice.read clock) := by
    have discardAnswer : Files.WriteActions.KernelKeeps property (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply readTime
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | ((try dsimp only) <;> first
        | with_reducible exact Files.WriteActions.KernelKeeps.getState
        | with_reducible exact Files.WriteActions.KernelKeeps.answer
        | with_reducible apply Files.WriteActions.KernelKeeps.ret
        | with_reducible apply Files.WriteActions.KernelKeeps.stop
        | with_reducible apply Files.WriteActions.KernelKeeps.branch
        | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readTime
    | with_reducible apply clockRead
    | with_reducible apply choice
    | with_reducible apply write
    | with_reducible exact sample _
    | (with_reducible apply accounting <;> intro <;> rfl)
    | ((try dsimp only) <;> first
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible apply Files.WriteActions.KernelKeeps.ret
      | with_reducible apply Files.WriteActions.KernelKeeps.stop
      | with_reducible apply Files.WriteActions.KernelKeeps.branch
      | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
      | split)

end Clock

/-- `clock_gettime` (228), any clock (the shape of `KfChild.clock_rows`). -/
theorem clock_q {owner : Tid} {k : KernelData} {raw answers cpu r}
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : QStep owner k r.kernel := by
  have which : catalog.lookup 228 = some (Handler.returning fun raw =>
    growingStacks (Time.ClockGettime.execute (.decode raw))) := rfl
  obtain ⟨_, _, _, _, body, _, sweep, final⟩ := Files.dispatch_return which ran
  rw [final]
  apply QStep.trans _ (QStep.of_eqs (Files.driver_tasks sweep) (Files.driver_processes sweep))
  refine Installs.retry_fields (P := QStep owner k) (Q := QStep owner k)
    (fun g a b c d e h => h.trans (QStep.of_eqs (ProvableZdr.Gate.Proof.Quiet.grow g a b c d e).tasks
      (ProvableZdr.Gate.Proof.Quiet.grow g a b c d e).processes)) ?_ (QStep.refl _) body
  apply clock_body_q
  · intro clock ctx last v h ran
    obtain ⟨time, kernel⟩ := Contracts.Sink.read_time_kernel ran
    exact kernel ▸ h.trans (QStep.of_memory (.update _ _ time rfl))
  · intro addr bytes full ctx next value h ran
    exact h.trans (QStep.of_memory (.write ran))
  · intro g pid f h shared
    exact h.trans (QStep.modifyProcess g pid f shared)
  · intro v ctx last value h ran
    obtain ⟨_, _, _, found, kernel⟩ := Contracts.Attempt.modifyCurrentTask_run ran
    rw [kernel]
    exact h.trans (QStep.setTask found _ rfl rfl)

/-- PID 1's SIGKILL to a separate group: the wake keeps every private queue and group, and the group's
new shared queue holds old entries and the unqueued SIGKILL. -/
theorem killQ_q {who : Tid} {k u : KernelData} {group : ProcessId} {tid : Tid}
    (effect : KillQx k group tid u) : QStep who k u := by
  have wp := wake_parts k group tid Signal.SIGKILL
  have taskBack : ∀ q t, (k.wakeForSignal group tid Signal.SIGKILL).1.task? q = some t →
      ∃ old, k.task? q = some old ∧ t.process = old.process ∧ t.pendingSignals = old.pendingSignals ∧
        t.blockedSignals = old.blockedSignals := by
    intro q t found
    have same := wp.1 q
    rw [found] at same
    cases prev : k.task? q with
    | none => rw [prev] at same; cases same
    | some old =>
      rw [prev] at same
      simp only [Option.map_some, Option.some.injEq, rowNoWake, Prod.mk.injEq] at same
      exact ⟨old, rfl, same.1, same.2.2.1, same.2.2.2.1⟩
  have taskSome : ∀ q, ((k.wakeForSignal group tid Signal.SIGKILL).1.task? q).isSome → (k.task? q).isSome := by
    intro q h
    obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨old, was, _⟩ := taskBack q t found
    simp [was]
  have sharedBack : ∀ pid p, (k.wakeForSignal group tid Signal.SIGKILL).1.process? pid = some p →
      ∃ old, k.process? pid = some old ∧ ∀ i ∈ p.sharedPending, i ∈ old.sharedPending := by
    intro pid p found
    have same := wp.2.2 pid
    rw [found] at same
    cases prev : k.process? pid with
    | none => rw [prev] at same; cases same
    | some old =>
      rw [prev] at same
      have view := Option.some.inj same
      simp only [processSignalView, Prod.mk.injEq] at view
      exact ⟨old, rfl, fun i mem => view.1 ▸ mem⟩
  cases effect with
  | unchanged => exact QStep.refl k
  | queued q hq fresh _ =>
    refine ⟨fun x t _ found i mem => ?_, fun pid p _ found i mem => ?_, fun x t old found was => ?_,
      fun x t old _ found was => ?_, fun x h => taskSome x h⟩
    · obtain ⟨old, was, _, pend, _⟩ := taskBack x t found
      exact .inl ⟨old, was, pend ▸ mem⟩
    · rw [SigStep.process?_modifyProcess'] at found
      split at found
      · rename_i h; subst h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp found
        rcases hq i mem with ⟨p0, h0, m⟩ | n
        · exact .inl ⟨p0, h0, m⟩
        · exact .inr n
      · obtain ⟨old, was, sh⟩ := sharedBack _ p found
        exact .inl ⟨old, was, sh i mem⟩
    · obtain ⟨old', was', pr, _⟩ := taskBack x t found
      rw [was] at was'
      cases was'
      exact pr
    · obtain ⟨old', was', _, _, msk⟩ := taskBack x t found
      rw [was] at was'
      cases was'
      exact msk
  | committed q hq fresh =>
    refine ⟨fun x t _ found i mem => ?_, fun pid p _ found i mem => ?_, fun x t old found was => ?_,
      fun x t old _ found was => ?_, fun x h => taskSome x h⟩
    · obtain ⟨old, was, _, pend, _⟩ := taskBack x t found
      exact .inl ⟨old, was, pend ▸ mem⟩
    · rw [SigStep.process?_modifyProcess'] at found
      split at found
      · rename_i h; subst h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp found
        rw [SigStep.process?_modifyProcess', if_pos rfl] at ha
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ha
        rcases hq i mem with ⟨p0, h0, m⟩ | n
        · exact .inl ⟨p0, h0, m⟩
        · exact .inr n
      · rename_i h
        rw [SigStep.process?_modifyProcess', if_neg h] at found
        obtain ⟨old, was, sh⟩ := sharedBack _ p found
        exact .inl ⟨old, was, sh i mem⟩
    · obtain ⟨old', was', pr, _⟩ := taskBack x t found
      rw [was] at was'
      cases was'
      exact pr
    · obtain ⟨old', was', _, _, msk⟩ := taskBack x t found
      rw [was] at was'
      cases was'
      exact msk

/-- PID 1's `kill` (62) at a reached reply: the site facts of `ExitRanged.kill_ranged`. -/
theorem killCall_q {h s w answers r} {who : Tid} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    QStep who s.external r.kernel := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected,present,phase⟩ := pendingSyscall_lookup p
  obtain ⟨active,sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl phase) number
  obtain ⟨_,_,tid,_,_,_,_,lo,hi,idArg,groupAt,family,groupFound,_⟩ := active
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [args, idArg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [idNat]
    change tid.val < 2^22 at hi
    omega
  have idInt := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent,lookup,owner,_⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (lookup.symm.trans present)
  apply q_dispatch (handler := Kill.execute) rfl _ ran
  intro last out body
  obtain ⟨_, _, effect, _⟩ := kill_child_effect_qx args
    (ctx := {kernel := s.external,answers,cpu := Engine.cpuInfo P}) selected present owner
    (group := tid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
    (by intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega)
    (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) body
  exact killQ_q effect

/-! ## The catalog -/

/-- Copy of `ExitRanged.rangedCatalog` (private). -/
private theorem qCatalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by
  decide

/-- Only PID 1 issues `kill` (a copy of `ExitRanged.parent_only_r`, private). -/
private theorem parent_only_q {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) {n : Nat}
    (number : (Engine.syscallNumber call.entry.context).toNat = n) (barred : n = 57 ∨ n = 62) :
    t = pid1 := by
  refine Classical.byContradiction (fun child => ?_)
  have listed := mi.childCalls.pending_number child call
  rw [number] at listed
  rcases barred with rfl | rfl <;> exact absurd listed (by decide)

/-- Every handler a reached reply runs but PID 1's fork is a `QStep` for its caller. -/
theorem handler_q {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (current : s.external.current = some t) (call : KernelData.PendingSyscall s.external t)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (notFork : (Engine.syscallNumber call.entry.context).toNat ≠ 57) : QStep t s.external r.kernel := by
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rcases qCatalog _ (nrIn_of_mi mi call) with
    simple | io | ioctl | socket | fork | exec | kill | arch | clock | group
  · exact .ofSig (simple_sig current mi.sockets (zombiesGone_of_facts facts) simple ran)
  · exact .ofSig (transfer_sig current ready mi.sockets (ChildCases.callerTargets mi call) io ran)
  · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
    exact .ofSig (handler_16_sig current ready (ChildCases.ioctlSite mi call n) (n ▸ ran))
  · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
    exact socket_q (n ▸ ran)
  · exact absurd fork notFork
  · have n : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq exec
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    have child : t ≠ pid1 := by
      rintro rfl
      obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
      have listed := registers.1.allowed
      rw [n] at listed
      exact absurd listed (by decide)
    have lone := ChildCases.loneChild inv mi found child
    have lead := facts.leaders t _ found
    rw [n] at ran
    refine .ofSig (handler_59_sig current ready mi.sockets found phase (by rw [lead]; rfl)
      (fun q x got same => ?_) ran)
    rcases lone.alone q x got with mine | isInit
    · exact mine
    · subst isInit
      obtain ⟨init, initFound, _, _, apart⟩ := lone.init
      obtain rfl := Option.some.inj (initFound.symm.trans got)
      exact (apart same).elim
  · have parent := parent_only_q mi call kill (.inr rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
    exact killCall_q inv call kill (n ▸ ran)
  · have n : Engine.syscallNumber call.entry.context = 158 := BitVec.eq_of_toNat_eq arch
    obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call n ran
    · exact QStep.refl _
    · obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      exact QStep.setTask found _ rfl rfl
  · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
    exact clock_q (n ▸ ran)
  · exact .ofSig (exit_group_sig inv mi call (BitVec.eq_of_toNat_eq group) ran)

/-! ## PID 1's fork (`ForkQueues`) -/

/-- PID 1's fork (`SigFork.fork_ranged`'s lookups): PID 1's settled row keeps its queue and group,
every other row is kept, the added task has an empty queue, copies PID 1's mask (0, so SIGPIPE is
unblocked) and leads the added group, whose shared queue is empty. -/
theorem fork_q {s : KernelState} {args answers cpu r} (mi : MachineInv s)
    (selected : s.external.current = some pid1)
    (dispatched : Syscalls.execute s.external 57 args answers cpu = .ok r) :
    ForkSub s.external r.kernel := by
  obtain ⟨_, v, last, ran, same, _⟩ := ForkRows.result_raw mi selected dispatched
  rw [same]
  rcases fork_result_bounds _ _ _ ran with err | ⟨lo, hi⟩
  · rw [fork_nonpositive_keeps_kernel selected (Int.le_of_lt err) ran]
    exact ⟨fun q t found _ m => ⟨t, found, m⟩, fun _ p found _ m => ⟨p, found, m⟩,
      fun q t old _ found was => by rw [found] at was; cases was; rfl,
      fun q t old found was => by rw [found] at was; cases was; rfl,
      fun q t found was => by rw [found] at was; cases was⟩
  obtain ⟨rest, packet, fresh⟩ := fork_answer_of_positive selected (by omega) ran
  obtain ⟨parent, entry, group, space, files, fs, caller, pending, proc, vm, table, context, spec⟩ :=
    fork_success_lookups ran
  let n := v.toInt.toNat
  have positive : 1 < n := by dsimp [n]; omega
  have small : n < pidMaxLimit := by dsimp [n]; omega
  obtain ⟨child, g, rows⟩ := Procs.fork_allocation_rows
    (c := {kernel := s.external, answers, cpu}) selected caller pending proc vm table context spec
    packet positive small fresh ran
  have absent : s.external.task? ⟨n⟩ = none := by
    cases hx : s.external.task? ⟨n⟩ with
    | none => rfl
    | some x =>
      exfalso
      have grp : (s.external.signalGroup? ⟨n⟩).isSome = true := by
        unfold KernelData.signalGroup?
        rw [hx]
        rfl
      have used : s.external.pidInUse ⟨n⟩ = true := by
        unfold KernelData.pidInUse
        rw [grp, Bool.true_or]
      have notUsed : s.external.pidInUse ⟨n⟩ = false := fresh
      rw [used] at notUsed
      cases notUsed
  have gAt : last.kernel.process? (⟨n⟩ : Tid).toProcessId = some g := by
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.getElem?_insert_self
  have parentAt : s.external.task? pid1 = some parent := by
    simpa only [KernelData.currentTask?, selected, Option.bind_some] using caller
  have zero : parent.blockedSignals = 0 := (mi.pid1.pid1Quiet.task parent parentAt).2.2
  refine ⟨fun q t found i mem => ?_, fun pid p found i mem => ?_, fun q t old ne found was => ?_,
    fun q t old found was => ?_, fun q t found was => ?_⟩
  · rw [rows.task?_eq] at found
    split at found
    · cases found; rw [rows.signals] at mem; cases mem
    · split at found
      · obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp found
        exact ⟨y, was, mem⟩
      · exact ⟨t, found, mem⟩
  · simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; rw [rows.shared] at mem; cases mem
    · exact ⟨p, by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using found, mem⟩
  · rw [rows.task?_eq] at found
    split at found
    · rename_i h
      subst h
      rw [absent] at was
      cases was
    · split at found
      · rename_i h
        exact absurd h.symm ne
      · rw [found] at was
        cases was
        rfl
  · rw [rows.task?_eq] at found
    split at found
    · rename_i h
      subst h
      rw [absent] at was
      cases was
    · split at found
      · obtain ⟨y, was', rfl⟩ := Option.map_eq_some_iff.mp found
        rw [was'] at was
        cases was
        rfl
      · rw [found] at was
        cases was
        rfl
  · rw [rows.task?_eq] at found
    split at found
    · cases found
      refine ⟨rows.signals, fun p hp => ?_, ?_⟩
      · rw [rows.leader, gAt] at hp
        cases hp
        exact rows.shared
      · rw [rows.mask, zero]
        first | decide | rfl
    · split at found
      · obtain ⟨y, was', rfl⟩ := Option.map_eq_some_iff.mp found
        rw [was'] at was
        cases was
      · rw [found] at was
        cases was

/-- `ForkQueues`: only PID 1 forks. -/
theorem forkQueues : ForkQueues := by
  intro h s w answers t r inv src current call pending number ran
  have mi := src.machine
  have parent := parent_only_q mi call number (.inl rfl)
  subst parent
  have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq number
  rw [n] at ran
  exact fork_q mi current ran

end ChildQueues

end ProvableZdr.Gate.Proof.KfSigkill
