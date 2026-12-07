import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedReached
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigPlain
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExitGroup
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigFork
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Proof.Machine.ChildCensus
import ProvableZdr.Gate.Proof.Machine.Pid1Install

/-! # Every permitted reply handler and every exit stage keeps `Ranged` (`replyRanged`)

The handler catalog split of `PubHandlers.handler_pub` and `KillReply.handler_killAt`, with the
parent's `handler_<n>_sig` lemmas (`SigStep.ranged`) where they apply:
* the scalar handlers, `wait4` and the descriptor allocators (`simple_sig`);
* the transfers (`transfer_sig`), `ioctl` (`handler_16_sig`), the child's `execve`
  (`handler_59_sig`, the caller being the lone child) and `exit_group` (`exit_group_sig`);
* PID 1's `fork` (`fork_ranged`).

Three handlers are walked here for `Ranged` alone, since their `SigStep` lemmas take site facts
this file does not need: `socket` (41, any arguments: the tables are kept), `clock_gettime` (228,
any clock: the walk of `KillSimple.clock_kill` with `Ranged`), and PID 1's `kill` (62:
`kill_child_effect_q`'s queue holds old entries and SIGKILL, and the commit is SIGKILL's,
`killQ_ranged`). `arch_prctl` (158) keeps the kernel or sets the caller's saved entry.

The exit stages are `exiting_edge_sig`: the exiting task is the child (PID 1 is alive), it leads its
group outside namespace init, and every group's parent is PID 1 or none. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-! ## `Ranged` frames -/

theorem Ranged.tables {k u : KernelData} (r : Ranged k) (tasks : u.tasks = k.tasks)
    (procs : u.processes = k.processes) : Ranged u :=
  Ranged.of_retained (fun q => by simp only [KernelData.task?, tasks])
    (fun pid p f => by simpa only [KernelData.process?, procs] using f) r

theorem Ranged.setTask {k : KernelData} (r : Ranged k) {q : Tid} {old : Task} (found : k.task? q = some old)
    (new : Task) (view : taskSignalView new = taskSignalView old) : Ranged (k.setTask q new) := by
  refine Ranged.of_retained (k := k) (u := k.setTask q new) (fun x => ?_) (fun pid p f => f) r
  rw [task?_setTask]
  by_cases same : q = x
  · subst x; simp [found, view]
  · simp [same]

theorem Ranged.grow {k : KernelData} (r : Ranged k) (id start count perm kind) :
    Ranged (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow; split <;> exact r.tables rfl rfl

theorem Ranged.memory {k u : KernelData} (r : Ranged k) (frame : Procs.MemoryFrame k u) : Ranged u := by
  cases frame; exact r.tables rfl rfl

/-- `Ranged` from row facts: every task keeps its queue and exit work; each group's new shared
entries are SIGKILL, and its committed status is kept or is SIGKILL's. -/
theorem Ranged.of_rows {k u : KernelData} (r : Ranged k)
    (tasks : ∀ q t, u.task? q = some t → ∃ old, k.task? q = some old ∧
      t.pendingSignals = old.pendingSignals ∧ t.exitWork = old.exitWork)
    (procs : ∀ pid p, u.process? pid = some p → ∃ old, k.process? pid = some old ∧
      (∀ i ∈ p.sharedPending, i ∈ old.sharedPending ∨ i.number = Signal.SIGKILL) ∧
      (p.groupExit = old.groupExit ∨ p.groupExit = some (.killed Signal.SIGKILL false)) ∧
      p.leaderExitStatus = old.leaderExitStatus) : Ranged u := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q t found i mem
    obtain ⟨old, was, pend, _⟩ := tasks q t found
    exact r.pending q old was i (pend ▸ mem)
  · intro q t w found work
    obtain ⟨old, was, _, wk⟩ := tasks q t found
    exact r.work q old w was (wk ▸ work)
  · intro pid p found i mem
    obtain ⟨old, was, sh, _, _⟩ := procs pid p found
    rcases sh i mem with m | n
    · exact r.shared pid old was i m
    · rw [n]; exact SigStep.kill_range
  · intro pid p st found g
    obtain ⟨old, was, _, ge, _⟩ := procs pid p found
    rcases ge with e | e
    · exact r.group pid old st was (e ▸ g)
    · rw [e] at g; cases g; exact SigStep.kill_range
  · intro pid p st found l
    obtain ⟨old, was, _, _, le⟩ := procs pid p found
    exact r.leader pid old st was (le ▸ l)

/-! ## Walking a handler body with `Ranged` -/

/-- `op` keeps `Ranged`. -/
abbrev RKeeps {α : Type} (op : SysM α) : Prop := Files.WriteActions.KernelKeeps Ranged op

namespace RKeeps

theorem read {α : Type} {op : SysM α} (reads : Reads op) : RKeeps op :=
  fun h ran => reads ran ▸ h

theorem loop {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, RKeeps (f x a)) : RKeeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := Ranged) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := Ranged) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, RKeeps (f i a)) : RKeeps (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

theorem growing {α : Type} {op : SysM α} (body : RKeeps op) : RKeeps (growingStacks op) :=
  fun m run => Contracts.Sink.growing_stacks_preserves op Ranged Ranged
    (fun _ _ _ old r => body old r) (fun _ a b c d e old => Ranged.grow old a b c d e) m run

theorem currentTask (f : Task → Task) (view : ∀ x, taskSignalView (f x) = taskSignalView x) :
    RKeeps (modifyCurrentTask f) := by
  intro c last out m ran
  obtain ⟨tid, x, _, row, eq⟩ := run_modifyCurrentTask ran
  rw [eq]; exact m.setTask row _ (view x)

theorem process (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, processSignalView (f p) = processSignalView p) :
    RKeeps (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ m ⟨⟩
  apply Ranged.of_setter _ m
  refine ⟨fun _ => rfl, fun q => ?_⟩
  rw [Procs.process?_modifyProcess]
  split
  · subst q; cases c.kernel.process? pid <;> simp [same]
  · rfl

end RKeeps

/-- The structural steps of a handler walk for `RKeeps`. -/
macro "ranged_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.RKeeps.read Walk.Reads.getState
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.RKeeps.read Walk.Reads.task
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.RKeeps.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.RKeeps.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.RKeeps.range _ _ _ (fun _ _ => ?_)
  | split)

theorem ranged_dispatch {k : KernelData} {nr raw answers cpu r handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out, last) →
      Ranged last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Ranged r.kernel :=
  (dispatch_rel (R := Ranged) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m q => m.tables q.tasks q.processes) ran).1

theorem ranged_returning {k : KernelData} {nr raw answers cpu r}
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out, last) →
      Ranged last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Ranged r.kernel := by
  apply ranged_dispatch which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := returning_run run
  exact body accepted

/-! ## `socket`, `clock_gettime`, `kill` -/

/-- `socket` (41), any arguments: a reservation or an installed description keeps the tables. -/
theorem socket_ranged {k : KernelData} {raw answers cpu r} (m : Ranged k)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : Ranged r.kernel :=
  ranged_returning (fun a => Socket.Create.execute (.decode a)) rfl
    (fun run => Installs.socket_preserves Ranged (fun _ _ _ h => h.tables rfl rfl)
      (fun _ _ _ _ _ _ _ h => h.tables rfl rfl) _ m run) ran

/-- `clock_gettime` (228), any clock (the walk of `KillSimple.clock_kill`). -/
theorem clock_ranged {k : KernelData} {raw answers cpu r} (m : Ranged k)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : Ranged r.kernel := by
  have read (n) : RKeeps ((privconst% LinuxUser.Syscalls.Time.ClockGettime
      LinuxUser.Syscalls.Time.ClockGettime.readClock) n) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
    repeat' first
      | with_reducible exact Files.WriteActions.KernelKeeps.current
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | ranged_walk
  have time (clock : Clock) : RKeeps (Time.readTime clock) := fun m run =>
    Ranged.of_setter ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.ClockRead.time) _ run) m
  have bytes (a b f) : RKeeps (writeUserBytes a b f) := fun m run => m.memory (Procs.MemoryFrame.write run)
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`.
  have choice (clock : Clock) : RKeeps (Time.ClockGettime.Choice.read clock) := by
    have discardAnswer : RKeeps (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply time
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | ranged_walk
  have body (a : Time.ClockGettime.Arguments) : RKeeps (Time.ClockGettime.execute a) := by
    unfold Time.ClockGettime.execute
    repeat' first
      | with_reducible apply read
      | with_reducible apply choice
      | with_reducible apply time
      | with_reducible apply bytes
      | with_reducible exact RKeeps.process _ _ (fun _ => rfl)
      | with_reducible exact RKeeps.currentTask _ (fun _ => rfl)
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | ranged_walk
  exact ranged_returning (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
    (fun run => RKeeps.growing (body _) m run) ran

/-- PID 1's SIGKILL to a separate group: the wake keeps every queue and exit work, the group's new
queue holds old entries and SIGKILL, and a commit is SIGKILL's. -/
theorem killQ_ranged {k u : KernelData} {group : ProcessId} {tid : Tid} (effect : KillQ k group tid u)
    (r : Ranged k) : Ranged u := by
  have wp := wake_parts k group tid Signal.SIGKILL
  have taskBack : ∀ q t, (k.wakeForSignal group tid Signal.SIGKILL).1.task? q = some t →
      ∃ old, k.task? q = some old ∧ t.pendingSignals = old.pendingSignals ∧ t.exitWork = old.exitWork := by
    intro q t found
    have same := wp.1 q
    rw [found] at same
    cases prev : k.task? q with
    | none => rw [prev] at same; cases same
    | some old =>
      rw [prev] at same
      simp only [Option.map_some, Option.some.injEq, rowNoWake, Prod.mk.injEq] at same
      exact ⟨old, rfl, same.2.2.1, same.2.1⟩
  have procBack : ∀ pid p, (k.wakeForSignal group tid Signal.SIGKILL).1.process? pid = some p →
      ∃ old, k.process? pid = some old ∧ processSignalView p = processSignalView old := by
    intro pid p found
    have same := wp.2.2 pid
    rw [found] at same
    cases prev : k.process? pid with
    | none => rw [prev] at same; cases same
    | some old => rw [prev] at same; exact ⟨old, rfl, Option.some.inj same⟩
  cases effect with
  | unchanged => exact r
  | queued q hq fresh _ =>
    refine Ranged.of_rows r (fun x t found => taskBack x t found) (fun pid p found => ?_)
    rw [SigStep.process?_modifyProcess'] at found
    split at found
    · rename_i h; subst h
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨old, was, view⟩ := procBack _ w hw
      simp only [processSignalView, Prod.mk.injEq] at view
      refine ⟨old, was, fun i mem => ?_, .inl view.2.1, view.2.2⟩
      rcases hq i mem with ⟨p0, h0, m⟩ | n
      · rw [was] at h0; cases h0; exact .inl m
      · exact .inr n
    · obtain ⟨old, was, view⟩ := procBack _ p found
      simp only [processSignalView, Prod.mk.injEq] at view
      exact ⟨old, was, fun i mem => .inl (view.1 ▸ mem), .inl view.2.1, view.2.2⟩
  | committed q hq fresh =>
    refine Ranged.of_rows r (fun x t found => taskBack x t found) (fun pid p found => ?_)
    rw [SigStep.process?_modifyProcess'] at found
    split at found
    · rename_i h; subst h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [SigStep.process?_modifyProcess', if_pos rfl] at ha
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨old, was, view⟩ := procBack _ w hw
      simp only [processSignalView, Prod.mk.injEq] at view
      refine ⟨old, was, fun i mem => ?_, .inr rfl, view.2.2⟩
      rcases hq i mem with ⟨p0, h0, m⟩ | n
      · rw [was] at h0; cases h0; exact .inl m
      · exact .inr n
    · rename_i h
      rw [SigStep.process?_modifyProcess', if_neg h] at found
      obtain ⟨old, was, view⟩ := procBack _ p found
      simp only [processSignalView, Prod.mk.injEq] at view
      exact ⟨old, was, fun i mem => .inl (view.1 ▸ mem), .inl view.2.1, view.2.2⟩

/-- PID 1's `kill` (62) at a reached reply: the site facts of `PubKill.kill_pub`. -/
theorem kill_ranged {h s w answers r} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (rs : Ranged s.external) : Ranged r.kernel := by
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
  apply ranged_dispatch (handler := Kill.execute) rfl _ ran
  intro last out body
  obtain ⟨_, _, effect, _⟩ := kill_child_effect_q args
    (ctx := {kernel := s.external,answers,cpu := Engine.cpuInfo P}) selected present owner
    (group := tid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
    (by intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega)
    (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) body
  exact killQ_ranged effect rs

/-! ## The catalog -/

/-- The scalar handlers, `wait4` and the descriptor allocators, on behalf of the selected caller. -/
theorem simple_sig {owner : Tid} {k : KernelData} {nr raw answers cpu r}
    (selected : k.current = some owner) (sockets : OnlyVsockSockets k) (zombies : ZombiesGone k)
    (member : nr.toNat ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show nr = 2 from BitVec.eq_of_toNat_eq h] at ran; exact handler_2_sig selected ran
  · rw [show nr = 3 from BitVec.eq_of_toNat_eq h] at ran; exact handler_3_sig sockets selected ran
  · rw [show nr = 8 from BitVec.eq_of_toNat_eq h] at ran; exact handler_8_sig selected ran
  · rw [show nr = 9 from BitVec.eq_of_toNat_eq h] at ran; exact handler_9_sig selected ran
  · rw [show nr = 10 from BitVec.eq_of_toNat_eq h] at ran; exact handler_10_sig selected ran
  · rw [show nr = 11 from BitVec.eq_of_toNat_eq h] at ran; exact handler_11_sig selected ran
  · rw [show nr = 12 from BitVec.eq_of_toNat_eq h] at ran; exact handler_12_sig selected ran
  · rw [show nr = 33 from BitVec.eq_of_toNat_eq h] at ran; exact handler_33_sig sockets selected ran
  · rw [show nr = 34 from BitVec.eq_of_toNat_eq h] at ran; exact handler_34_sig selected ran
  · rw [show nr = 42 from BitVec.eq_of_toNat_eq h] at ran; exact handler_42_sig sockets selected ran
  · rw [show nr = 61 from BitVec.eq_of_toNat_eq h] at ran; exact handler_61_sig selected zombies ran
  · rw [show nr = 117 from BitVec.eq_of_toNat_eq h] at ran; exact handler_117_sig selected ran
  · rw [show nr = 119 from BitVec.eq_of_toNat_eq h] at ran; exact handler_119_sig selected ran
  · rw [show nr = 218 from BitVec.eq_of_toNat_eq h] at ran; exact handler_218_sig selected ran
  · rw [show nr = 230 from BitVec.eq_of_toNat_eq h] at ran; exact handler_230_sig selected ran
  · rw [show nr = 293 from BitVec.eq_of_toNat_eq h] at ran; exact handler_293_sig selected ran
  · rw [show nr = 302 from BitVec.eq_of_toNat_eq h] at ran; exact handler_302_sig selected ran
  · rw [show nr = 318 from BitVec.eq_of_toNat_eq h] at ran; exact handler_318_sig selected ran

private theorem rangedCatalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by
  decide

/-- Only PID 1 issues `fork` and `kill` (a copy of `parent_only`, `PubHandlers.lean`). -/
private theorem parent_only_r {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) {n : Nat}
    (number : (Engine.syscallNumber call.entry.context).toNat = n) (barred : n = 57 ∨ n = 62) :
    t = pid1 := by
  refine Classical.byContradiction (fun child => ?_)
  have listed := mi.childCalls.pending_number child call
  rw [number] at listed
  rcases barred with rfl | rfl <;> exact absurd listed (by decide)

/-- Every handler a reached reply runs keeps `Ranged`. -/
theorem handler_ranged {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (current : s.external.current = some t) (call : KernelData.PendingSyscall s.external t)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (rs : Ranged s.external) : Ranged r.kernel := by
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rcases rangedCatalog _ (nrIn_of_mi mi call) with
    simple | io | ioctl | socket | fork | exec | kill | arch | clock | group
  · exact (simple_sig current mi.sockets (zombiesGone_of_facts facts) simple ran).ranged rs
  · exact (transfer_sig current ready mi.sockets (ChildCases.callerTargets mi call) io ran).ranged rs
  · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
    exact (handler_16_sig current ready (ChildCases.ioctlSite mi call n) (n ▸ ran)).ranged rs
  · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
    exact socket_ranged rs (n ▸ ran)
  · have parent := parent_only_r mi call fork (.inl rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq fork
    exact fork_ranged mi current (n ▸ ran) rs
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
    refine (handler_59_sig current ready mi.sockets found phase (by rw [lead]; rfl)
      (fun q x got same => ?_) ran).ranged rs
    rcases lone.alone q x got with mine | isInit
    · exact mine
    · subst isInit
      obtain ⟨init, initFound, _, _, apart⟩ := lone.init
      obtain rfl := Option.some.inj (initFound.symm.trans got)
      exact (apart same).elim
  · have parent := parent_only_r mi call kill (.inr rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
    exact kill_ranged inv call kill (n ▸ ran) rs
  · have n : Engine.syscallNumber call.entry.context = 158 := BitVec.eq_of_toNat_eq arch
    obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call n ran
    · exact rs
    · obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      exact rs.setTask found _ (by simp [taskSignalView, Task.exitWork, phase])
  · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
    exact clock_ranged rs (n ▸ ran)
  · exact (exit_group_sig inv mi call (BitVec.eq_of_toNat_eq group) ran).ranged rs

/-- An exit stage of the current task through completion keeps `Ranged`. -/
theorem exit_stage_ranged {s u : KernelState} {answers es} (mi : MachineInv s) {t task work r}
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s t r = .next u es) (rs : Ranged s.external) : Ranged u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  have child : t ≠ pid1 := by
    rintro rfl
    obtain ⟨t0, init, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (init.symm.trans found)
    simp [Task.exitWork, phase] at alive
  have lead : task.process = t.toProcessId := facts.leaders t task found
  have outside : t.toProcessId ≠ .namespaceInit := fun eq => child (congrArg ProcessId.leaderTid eq)
  refine (exiting_edge_sig mi.sockets current found phase (lead ▸ outside)
    (fun pid g got same => ?_) ran done_).ranged rs
  by_cases init : pid = .namespaceInit
  · subst init
    rw [facts.initParent g got] at same
    cases same
  · rw [facts.parents pid g got init] at same
    exact child (Option.some.inj same).symm

theorem replyRanged : ReplyRanged := by
  intro h s w u es answers inv mi _ _
  exact ⟨fun t call r current _ ran rs => handler_ranged inv mi current call ran rs,
    fun t task work r current found phase ran done_ rs => exit_stage_ranged mi current found phase ran done_ rs⟩

end ProvableZdr.Gate.Proof.KfSigkill
