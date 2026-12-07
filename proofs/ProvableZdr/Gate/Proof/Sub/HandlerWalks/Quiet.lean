import ProvableZdr.Gate.Contracts.Cleanup.OpenNsm
import ProvableZdr.Gate.Contracts.Reply.SleepEvents
import ProvableZdr.Gate.Contracts.Reply.WaitEvents
import ProvableZdr.Gate.Contracts.Reply.KillEvents
import ProvableZdr.Gate.Contracts.Sink.ReplyCompletion
import ProvableZdr.Gate.Contracts.Sink.PidArgument
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlRefresh
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.IO
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitTables

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls
open Contracts.Attempt (run_bind_ok)

def QuietAt (nr : Nat) (d : Decision) : Prop :=
  ∀ {h s w u es c}, Invariant installed h s w → MachineInv s →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
    c.tid = pid1 → c.nr = nr →
    (nr ∈ [0, 3] → ∀ f, (Edge.mk s d u es).callFile c = some f → ∃ id, f.target = .pipe id) →
    es.filterMap installed.vsock.output = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests

namespace Nsm

def Keeps {α : Type} (body : SysM α) : Prop :=
  ∀ {ctx v next}, body.run ctx = .ok (v, next) → next.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests

theorem bind {α β : Type} {body : SysM α} {tail : α → SysM β}
    (first : Keeps body) (rest : ∀ x, Keeps (tail x)) : Keeps (body >>= tail) := by
  intro ctx v next ran
  obtain ⟨a, mid, one, two⟩ := run_bind_ok ran
  exact (rest a two).trans (first one)

theorem ret {α : Type} (x : α) : Keeps (pure x) := by
  intro ctx v next ran
  cases ran
  rfl

theorem fail {α : Type} (stop : Stop) : Keeps (throw stop : SysM α) := by
  intro ctx v next ran
  cases ran

theorem getCtx : Keeps (get : SysM Context) := by
  intro ctx v next ran
  cases ran
  rfl

theorem changeCtx (f : Context → Context)
    (same : ∀ ctx, (f ctx).kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests) : Keeps (modify f) := by
  intro ctx v next ran
  cases ran
  exact same ctx

theorem modify (f : KernelData → KernelData) (same : ∀ k, (f k).drivers.nsmRequests = k.drivers.nsmRequests) :
    Keeps (modifyKernel f) := by
  intro ctx v next ran
  cases ran
  exact same ctx.kernel

theorem answer : Keeps readAnswer := by
  rintro ⟨k,answers,events,failed,cpu⟩ v next ran
  cases answers <;> cases ran <;> rfl

local macro "log_step" : tactic => `(tactic| first
  | apply ret
  | apply fail
  | apply getCtx
  | apply answer
  | (apply modify; intro; rfl)
  | (apply changeCtx; intro; rfl)
  | (apply bind <;> try intro)
  | (dsimp only)
  | split)

theorem growing {α : Type} {body : SysM α} (keep : Keeps body) : Keeps (growingStacks body) := by
  intro ctx v next ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize hf : ctx.answers.length + 1 = fuel at ran
  generalize hk : ctx.kernel = k at ran
  generalize ha : ctx.answers = answers at ran
  clear hf hk ha
  induction fuel generalizing k answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · have recurred := ih _ _ ran
        unfold StackGrowth.grow at recurred
        split at recurred <;> exact recurred
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep ok
    · contradiction

theorem stack (task : Task) (access : AddressSpace.Access) (addr length : Nat) :
    Keeps ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor)
      task access addr length) := by
  rw [Contracts.Attempt.checkStackGrowthFor_def]
  unfold readSucceedsOr
  repeat' log_step

theorem access (mode : AddressSpace.Access) (addr length : Nat) :
    Keeps (checkUserAccess mode addr length) := by
  unfold checkUserAccess checkUserAccessFor
  repeat' first | apply stack | log_step

theorem space : Keeps getAddressSpace := by
  unfold getAddressSpace
  repeat' log_step

theorem blocking (w : Wait) : Keeps (block w) := by
  intro ctx v next ran
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  rfl

theorem sleep (args : Time.Nanosleep.Arguments) : Keeps (Time.Nanosleep.execute args) := by
  have timer (id : Int) (abs : Bool) : Keeps ((privconst% LinuxUser.Syscalls.Time.Nanosleep
      LinuxUser.Syscalls.Time.Nanosleep.timerClock) id abs) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
    repeat' log_step
  have read (addr) : Keeps (readUserTimeSpec addr) := by
    unfold readUserTimeSpec readUserBytes readSucceedsOr
    repeat' first | apply access | apply space | log_step
  have deadline (clock n) : Keeps (Time.deadlineIn clock n) := by
    unfold Time.deadlineIn Time.readTime setTime
    repeat' log_step
  unfold Time.Nanosleep.execute
  repeat' first
    | apply timer
    | apply read
    | apply deadline
    | apply blocking
    | unfold modifyCurrentTask
    | unfold getCurrentTask
    | unfold getCurrent
    | log_step

theorem store {k u : KernelData} (edits : KernelFrame.StoreEdits k u) :
    u.drivers.nsmRequests = k.drivers.nsmRequests := by
  cases Procs.MemoryFrame.of_stores edits
  rfl

theorem write (addr bytes full) : Keeps (writeUserBytes addr bytes full) :=
  fun ran => store (Quiet.Retry.writeEdits ran)

theorem word (addr value) : Keeps (writeUser32 addr value) :=
  fun ran => store (KernelFrame.StoreEdits.write32 ran)

theorem waitBody (target : WaitTarget) (addr usage : BitVec 64) (nohang : Bool) :
    Keeps ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
  intro ctx val last ran
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨caller, mid, select, tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl, _⟩ := run_getCurrentTask select
  have body := Transfers.run_get_bind tail
  let I := fun k : KernelData => k.drivers.nsmRequests = mid.kernel.drivers.nsmRequests
  have lift {α : Type} {act : SysM α} (keep : Keeps act) : Files.WriteActions.KernelKeeps I act :=
    fun old r => (keep r).trans old
  have account (pid parent : ProcessId) (total : ResourceUsage) : Files.WriteActions.KernelKeeps I (setKernel
      ((mid.kernel.reapProcess pid).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add total})) := by
    rintro _ _ _ _ ⟨⟩
    rfl
  have choose {α : Type} (f : α → ProcessId) (hd : α) (tl : List α) : Keeps (selectChild f hd tl) :=
    fun r => congrArg (fun k : KernelData => k.drivers.nsmRequests) (Contracts.Attempt.selectChild_keeps _ _ _ _ _ _ r)
  have usageRead : Keeps (LinuxUser.Syscalls.Wait4.UsageChoice.read) :=
    fun run => congrArg (fun k : KernelData => k.drivers.nsmRequests) (Contracts.Attempt.readUsage_keeps _ _ _ run)
  have status (core st) : Keeps ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) core st) :=
    fun run => congrArg (fun k : KernelData => k.drivers.nsmRequests) (Contracts.Attempt.statusWord_spec run).1
  suffices stays : Files.WriteActions.KernelKeeps I _ from stays rfl body
  repeat' first
    | with_reducible apply account
    | with_reducible apply lift (choose ..)
    | with_reducible exact lift usageRead
    | with_reducible apply lift (status ..)
    | with_reducible apply lift (write ..)
    | with_reducible apply lift (word ..)
    | with_reducible apply lift (blocking ..)
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | with_reducible apply Files.WriteActions.KernelKeeps.branch
    | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
    | dsimp only
    | split

theorem wait (args : RawArguments) : Keeps (Wait4.execute args) := by
  unfold Wait4.execute
  repeat' first | apply waitBody | log_step

theorem driver {space : AddressSpaceId} {ctx next : Context}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),next)) :
    next.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests :=
  congrArg Prod.fst ((privconst% ProvableZdr.Gate.Contracts.Cleanup.OpenNsm
    ProvableZdr.Gate.Proof.Cleanup.OpenLog.driver_logOf) ran)

/-- Driver release on a scalar return and the blocked fast path both retain the handler log. -/
theorem outcome_at {k nr raw answers cpu r body} (route : catalog.lookup nr = some body)
    (keep : ∀ {v last}, (body raw).run ⟨k, answers, [], none, cpu⟩ = .ok (v,last) →
      last.kernel.drivers.nsmRequests = k.drivers.nsmRequests)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold Syscalls.execute at ran
  rw [route] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair run
  obtain ⟨out, after⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at run
  obtain ⟨value, mid, handler, finish⟩ := Files.sysm_bind_ok run
  have first := keep handler
  cases value <;> dsimp only at finish <;> try (cases finish; exact first)
  obtain ⟨task, next, got, tail⟩ := Files.sysm_bind_ok finish
  obtain ⟨_, last, sweep, final⟩ := Files.sysm_bind_ok tail
  cases final
  have same : next = mid := by
    unfold getCurrentTask at got
    rw [StateT.run_bind, StateT.run_get, pure_bind] at got
    split at got <;> cases got
    rfl
  subst next
  exact (driver sweep).trans first

theorem outcome {k nr raw answers cpu r body} (route : catalog.lookup nr = some body)
    (keep : Keeps (body raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := outcome_at route (fun body => keep body) ran

theorem kill_effect {k u : KernelData} {group tid} (how : Contracts.Sink.ChildKillEffect k group tid u) :
    u.drivers.nsmRequests = k.drivers.nsmRequests := by
  have wake : (k.wakeForSignal group tid Signal.SIGKILL).1.drivers.nsmRequests = k.drivers.nsmRequests := by
    unfold KernelData.wakeForSignal
    repeat' first | rfl | dsimp only [Id.run, pure] | split
  cases how <;> first | rfl | exact wake

theorem kill_body_effect {h s w answers out last} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (body : (Kill.execute (Engine.syscallArguments p.entry.context)).run
      ⟨s.external, answers, [], none, Engine.cpuInfo P⟩ = .ok (out,last)) :
    ∃ v tid group, out = .returns v ∧ last.events = [] ∧
      Contracts.Sink.ChildKillEffect s.external group tid last.kernel ∧ tid ≠ pid1 ∧ group ≠ p.task.process := by
  let args := Engine.syscallArguments p.entry.context
  have present := (Contracts.Attempt.ref_task p).1
  obtain ⟨active, sig⟩ := inv.endpoint.refined.kill.pending _ _ present
    (.inl (Contracts.Attempt.ref_task p).2.1) number
  obtain ⟨_, _, tid, _, _, _, _, lo, hi, target, resolved, family, groupAt, _⟩ := active
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := Contracts.Sink.low_pid hi target
  have value : (args.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [value]
    change tid.val < 2^22 at hi
    omega
  have signed := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent, lookup, owner, _⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (lookup.symm.trans present)
  have separate : tid.toProcessId ≠ .namespaceInit := by
    intro eq
    have same := congrArg ProcessId.val eq
    change tid.val = 1 at same
    omega
  have other : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) ≠ pid1 := by
    rw [decoded]
    intro eq
    have same := congrArg Tid.val eq
    change tid.val = 1 at same
    omega
  obtain ⟨v,outcome,change,rawEvents⟩ := Contracts.Sink.kill_child_effect args
    (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) p.selected present owner
    (group := tid.toProcessId) (by simpa only [decoded] using resolved) groupAt separate
    (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [signed, value]; omega) (by rw [signed, value]; exact_mod_cast hi) body
  exact ⟨_,_,_,outcome,rawEvents,change,other,owner ▸ separate⟩

theorem kill_body_frame {h s w answers out last} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (body : (Kill.execute (Engine.syscallArguments p.entry.context)).run
      ⟨s.external, answers, [], none, Engine.cpuInfo P⟩ = .ok (out,last)) :
    (∃ v, out = .returns v) ∧ last.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      last.events = [] ∧ last.kernel.task? pid1 = some p.task ∧
      Contracts.Sink.pipeTables last.kernel = Contracts.Sink.pipeTables s.external ∧
      last.kernel.drivers.kvm.vms = s.external.drivers.kvm.vms := by
  have present := (Contracts.Attempt.ref_task p).1
  obtain ⟨v,_,_,outcome,rawEvents,change,other,separate⟩ := kill_body_effect inv p number body
  have wake := Contracts.Sink.child_wake present other separate Signal.SIGKILL
  refine ⟨⟨v,outcome⟩, kill_effect change, rawEvents, ?_⟩
  generalize eq : last.kernel = k at change ⊢
  cases change <;> first | exact ⟨present,rfl,rfl⟩ | exact ⟨wake.2.2,wake.1,wake.2.1⟩

theorem kill_body {h s w answers out last} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (body : (Kill.execute (Engine.syscallArguments p.entry.context)).run
      ⟨s.external, answers, [], none, Engine.cpuInfo P⟩ = .ok (out,last)) :
    (∃ v, out = .returns v) ∧ last.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      last.events = [] ∧ last.kernel.task? pid1 = some p.task := by
  obtain ⟨out,log,events,found,_⟩ := kill_body_frame inv p number body
  exact ⟨out,log,events,found⟩

theorem kill_at {h s w answers r} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  have route : catalog.lookup 62 = some Kill.execute := rfl
  exact outcome_at route (fun body => (kill_body inv p number body).2.1) ran

end Nsm

/-- Lift the number-specific log from a raw PID-1 dispatch through actual syscall completion. -/
theorem reply_log {s u answers es c} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (_who : c.tid = pid1)
    (raw : ∀ r, Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args answers
      (Engine.cpuInfo P) = .ok r → r.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨ref, pending, nr, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  cases KernelFrame.reply mi step with
  | syscall call r lookup handler _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    cases Option.some.inj (ref.selected.symm.trans call.selected)
    cases Option.some.inj (lookup.symm.trans pending)
    exact (congrArg (fun k : KernelData => k.drivers.nsmRequests) stored.fields).trans (raw r (by simpa [nr, args] using handler))
  | exit r cur row phase _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (ref.selected.symm.trans cur)
    have facts := Contracts.Attempt.ref_task ref
    cases Option.some.inj (facts.1.symm.trans row)
    rw [facts.2.1] at phase
    contradiction
  | start cur row phase _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (ref.selected.symm.trans cur)
    have facts := Contracts.Attempt.ref_task ref
    cases Option.some.inj (facts.1.symm.trans row)
    rw [facts.2.1] at phase
    contradiction

theorem quiet_sleep_reply (answers : List Answer) : QuietAt 230 (.reply answers) := by
  intro h s w u es c inv mi step seen who nr _
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr] at ran
  have events := Contracts.Reply.sleep_reply_events inv ran done_
  refine ⟨by simp [events], reply_log mi step seen who ?_⟩
  intro res dispatch
  rw [nr] at dispatch
  have route : catalog.lookup 230 = some (fun args =>
      growingStacks (Time.Nanosleep.execute (.decode args))) := rfl
  exact Nsm.outcome route (Nsm.growing (Nsm.sleep _)) dispatch

theorem quiet_wait_reply (answers : List Answer) : QuietAt 61 (.reply answers) := by
  intro h s w u es c inv mi step seen who nr _
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr] at ran
  have events := Contracts.Reply.wait_reply_events inv ran done_
  refine ⟨by simp [events], reply_log mi step seen who ?_⟩
  intro res dispatch
  rw [nr] at dispatch
  have route : catalog.lookup 61 = some (fun args => growingStacks (Wait4.execute args)) := rfl
  exact Nsm.outcome route (Nsm.growing (Nsm.wait _)) dispatch

/-- PID 1's SIGKILL handler returns a scalar even when its child has already exited. -/
theorem kill_reply_completed {h s w u es c answers} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 62) :
    ∃ n, c.result = some n := by
  obtain ⟨p, pending, number, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  revert p pending number args
  rw [who]
  intro p _ number args
  obtain ⟨r, dispatch, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr,args] at dispatch
  have route : catalog.lookup 62 = some Kill.execute := rfl
  obtain ⟨last,body,_,tasks⟩ := Cleanup.OpenEvents.dispatch_outcome_frame route dispatch
  obtain ⟨⟨v,out⟩,_,_,row⟩ := Nsm.kill_body inv p (number.symm.trans nr) body
  have quiet (t) (hit : r.kernel.task? pid1 = some t) : t.signalPending = false := by
    have orig : last.kernel.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using hit
    cases Option.some.inj (orig.symm.trans row)
    exact inv.endpoint.pid1Quiet.not_pending (Contracts.Attempt.ref_task p).1
  obtain ⟨user,rax,_⟩ := Cleanup.completed_reply_value out quiet done_
  exact ⟨_, Cleanup.observed_completed_result seen (who ▸ user) rax⟩

/-- Sending SIGKILL to the attempt's child preserves every pipe queue and open description.
The native wake updates a task and a process, and neither the driver release nor the quiet
completion changes these two tables. -/
theorem kill_reply_pipeTables {h s w u es c answers} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 62) :
    Contracts.Sink.pipeTables u.external = Contracts.Sink.pipeTables s.external := by
  obtain ⟨p,pending,number,args,_⟩ := Contracts.Attempt.call_reply rfl seen
  revert p pending number args
  rw [who]
  intro p _ number args
  obtain ⟨r,dispatch,done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr,args] at dispatch
  have route : catalog.lookup 62 = some Kill.execute := rfl
  obtain ⟨last,body,_,_,sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release route dispatch
  obtain ⟨out,_,_,row,tables,vms⟩ := Nsm.kill_body_frame inv p (number.symm.trans nr) body
  obtain ⟨pipes,opened⟩ := Prod.mk.inj tables
  have clean : LinuxUserProofs.VM.NoKvm last.kernel :=
    ⟨fun i f atF => inv.endpoint.noKvm.files i f (opened ▸ atF),vms ▸ inv.endpoint.noKvm.vms⟩
  have same := sweep clean
  have quiet (t) (hit : r.kernel.task? pid1 = some t) : t.signalPending = false := by
    rw [same] at hit
    cases Option.some.inj (hit.symm.trans row)
    exact inv.endpoint.pid1Quiet.not_pending (Contracts.Attempt.ref_task p).1
  exact (Contracts.Sink.reply_completion_tables (.inl out) quiet done_).trans (same ▸ tables)

theorem quiet_kill_reply (answers : List Answer) : QuietAt 62 (.reply answers) := by
  intro h s w u es c inv mi step seen who nr _
  obtain ⟨p, pending, number, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  revert p pending number args
  rw [who]
  intro p _ number args
  have kill := number.symm.trans nr
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr, args] at ran
  have events := Contracts.Reply.kill_reply_events p inv kill ran done_
  refine ⟨by simp [events], reply_log mi step seen who ?_⟩
  intro res dispatch
  rw [nr, args] at dispatch
  exact Nsm.kill_at inv p kill dispatch

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
