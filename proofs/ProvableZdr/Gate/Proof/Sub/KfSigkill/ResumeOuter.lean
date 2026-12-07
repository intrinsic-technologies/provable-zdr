import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeKill

/-! # A resume edge keeps the child's kill fields and emits no exit

The chosen body of the resumed wait is handled in `ResumeKill`. Here: the step around it
(`resumeStep`, by `Resume.RetryTrace` for the kernel and by a walk for the events), the driver
release and the stack-growth retries. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Walk
open Contracts.Reply.HandlerEvents

/-! ## Releases emit socket outputs only -/

/-- On lean-x86 a release emits only `vsockClose` outputs (`LinuxLemmas.Close.releaseOutputs`). -/
private theorem outputs_noExit (before after : KernelData) :
    NoExits (KernelData.releaseOutputs before after) := by
  intro pid st mem
  obtain ⟨_, eq, -⟩ := KernelData.mem_releaseOutputs mem
  cases eq

private theorem release_noExit {k u : KernelData} {fd es}
    (ran : k.releaseOpenFileCheckedE fd = .ok (u,es)) : NoExits es := by
  obtain ⟨-, -, rfl⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact outputs_noExit _ _

/-! ## An events-only walk -/

/-- The operation appends no exit event. -/
def EvSafe {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, op.run ctx = .ok (v,last) → NoExits ctx.events → NoExits last.events

namespace EvSafe

theorem keeps {α : Type} {op : SysM α} (k : KeepsEvents op) : EvSafe op := fun ran old => (k ran) ▸ old

theorem seq {α β : Type} {a : SysM α} {f : α → SysM β} (x : EvSafe a) (y : ∀ v, EvSafe (f v)) :
    EvSafe (a >>= f) := by
  intro ctx v last ran old
  obtain ⟨w,mid,first,second⟩ := run_bind_ok ran
  exact y w second (x first old)

theorem stopFirst {α β : Type} (stop : Stop) (f : α → SysM β) : EvSafe (throw stop >>= f) := by
  rintro _ _ _ ⟨⟩

/-- `resumeStep`'s release tail installs the released kernel with `setReleased` (lean-x86), whose
outputs are socket closes only (`KernelData.mem_releaseOutputs`). -/
theorem released (k : KernelData) : EvSafe (setReleased k) := by
  intro ctx v last ran old
  rw [setReleased_run] at ran
  cases ran
  exact old.append (outputs_noExit _ _)

end EvSafe

/-- `readIfNext` reads at most the next answer: the kernel and the events stay. -/
private theorem readIfNext_frame {a : Answer} {ctx m : Context} {g : Bool}
    (ran : (readIfNext a).run ctx = .ok (g, m)) : m.kernel = ctx.kernel ∧ m.events = ctx.events := by
  rcases ctx with ⟨k, answers, evs, gr, cpu⟩
  unfold readIfNext at ran
  obtain ⟨x, m0, rx, rest⟩ := run_bind_ok ran
  have hm : m0 = ⟨k, answers, evs, gr, cpu⟩ := by
    unfold peekAnswer? at rx
    obtain ⟨_, m1, r1, rx⟩ := run_bind_ok rx
    cases r1
    exact (Contracts.Attempt.pure_run rx).2
  subst hm
  split at rest
  · obtain ⟨-, rfl⟩ := Contracts.Attempt.pure_run rest
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, m2, rd, tail⟩ := run_bind_ok rest
    obtain ⟨-, rfl⟩ := Contracts.Attempt.pure_run tail
    cases answers <;> cases rd <;> exact ⟨rfl, rfl⟩

private theorem chosenEv {α : Type} {op : SysM α} {ctx last v} (ran : op.run ctx = .ok (v,last))
    (before : NoExits ctx.events) (frame : EvSafe op) : NoExits last.events := frame ran before

/-- No gate wait resumes in place. -/
theorem gate_not_inPlace {owner : Tid} {t : Task} {e : SyscallEntry} {w : Wait} (gate : GateWait w)
    (step : SysM (BitVec 64)) : (waitOperations owner t e w).resume ≠ .inPlace step := by
  cases w <;> try exact False.elim gate
  all_goals try (intro h; cases h; done)
  rename_i sw
  cases sw <;> try exact False.elim gate
  rename_i vw
  cases vw <;> intro h <;> cases h

set_option hygiene false in
local macro "ev_dead" : tactic => `(tactic|
  first | (cases tail; done) | (obtain ⟨_, _, bad, _⟩ := run_bind_ok tail; cases bad; done))

set_option hygiene false in
/-- `resumeStep` from the chosen body on, for the events. -/
local macro "ev_rest" : tactic => `(tactic|
  (obtain ⟨⟨body, interrupts⟩, c1, pureRan, tail⟩ := run_bind_ok tail
   cases pureRan
   dsimp only at tail
   split at tail
   · ev_dead
   obtain ⟨_, c2, setRan, tail⟩ := run_bind_ok tail
   cases setRan
   obtain ⟨outcome, c3, bodyRan, tail⟩ := run_bind_ok tail
   have later := bodies t e w _ found phase chosenBody rfl bodyRan (by exact c1ev)
   have task : KeepsEvents getCurrentTask := by unfold getCurrentTask; repeat' handler_event_step
   have modifyTask (f : Task → Task) : KeepsEvents (modifyCurrentTask f) := by
     unfold modifyCurrentTask modifyKernel getCurrent getCurrentTask
     repeat' handler_event_step
   apply chosenEv tail later
   clear tail
   cases outcome <;> dsimp only
   all_goals repeat' (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;> first
     | apply EvSafe.released
     | (apply EvSafe.stopFirst; done)
     | (apply EvSafe.keeps; first | apply modifyTask | exact task | apply keepGet | apply keepPure | apply keepThrow |
         (apply keepModify; intro; rfl))
     | refine EvSafe.seq ?_ (fun _ => ?_)
     | unfold getCurrentTask
     | unfold modifyCurrentTask
     | unfold modifyKernel
     | unfold getCurrent
     | (dsimp only)
     | split))

set_option maxHeartbeats 3000000 in
/-- One resume step of a task blocked on a gate wait appends no exit event when its chosen
body appends none. -/
theorem resumeStep_noExits {owner : Tid} {ctx last : Context} {v : BitVec 64}
    (gate : ∀ t e w, ctx.kernel.task? owner = some t → t.phase = .blocked e w → GateWait w)
    (bodies : ∀ t e w b, ctx.kernel.task? owner = some t → t.phase = .blocked e w →
      Resume.ChosenBody owner t e w b → ∀ {c : Context} {r next},
        c.kernel = Resume.started ctx.kernel owner t e → b.run c = .ok (r,next) →
        NoExits c.events → NoExits next.events)
    (ran : (resumeStep owner).run ctx = .ok (v,last)) (old : NoExits ctx.events) : NoExits last.events := by
  unfold resumeStep at ran
  have tail := Transfers.run_get_bind ran
  clear ran
  dsimp only at tail
  cases found : ctx.kernel.task? owner with
  | none => rw [found] at tail; cases tail
  | some t =>
  rw [found] at tail
  dsimp only at tail
  cases phase : t.phase with
  | blocked e w =>
    rw [phase] at tail
    dsimp only at tail
    by_cases selected : (ctx.kernel.current == some owner) = true
    · rw [ite_eq_left selected] at tail
      cases tail
    rw [ite_eq_right selected] at tail
    have g := gate t e w found phase
    cases eqR : (waitOperations owner t e w).resume with
    | inPlace st => exact absurd eqR (gate_not_inPlace g st)
    | signalOnly b =>
      rw [eqR] at tail
      dsimp only at tail
      have chosenBody := Resume.ChosenBody.signal eqR
      have c1ev : NoExits ctx.events := old
      ev_rest
    | asCurrent st =>
      rw [eqR] at tail
      dsimp only at tail
      obtain ⟨r, c0, ans, tail⟩ := run_bind_ok tail
      have ansKE : c0.kernel = ctx.kernel ∧ c0.events = ctx.events := by
        cases hI : (waitOperations owner t e w).interrupt with
        | none => rw [hI] at ans; cases ans; exact ⟨rfl, rfl⟩
        | some b' =>
          rw [hI] at ans
          dsimp only at ans
          obtain ⟨g, m, rg, rest⟩ := run_bind_ok ans
          have hm := readIfNext_frame rg
          cases g
          · simp only [Bool.not_false, ite_true] at rest
            obtain ⟨-, rfl⟩ := Contracts.Attempt.pure_run rest
            exact hm
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at rest
            obtain ⟨-, rfl⟩ := Contracts.Attempt.pure_run rest
            exact hm
      have c1ev : NoExits c0.events := ansKE.2 ▸ old
      cases r with
      | none =>
        dsimp only at tail
        have chosenBody := Resume.ChosenBody.retry eqR
        ev_rest
      | some bodyI =>
        have prov : (waitOperations owner t e w).interrupt = some bodyI := by
          cases hI : (waitOperations owner t e w).interrupt with
          | none => rw [hI] at ans; cases ans
          | some b' =>
            rw [hI] at ans
            dsimp only at ans
            obtain ⟨g, m, rg, rest⟩ := run_bind_ok ans
            cases g
            · simp only [Bool.not_false, ite_true] at rest
              cases (Contracts.Attempt.pure_run rest).1
            · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at rest
              cases (Contracts.Attempt.pure_run rest).1
              rfl
        dsimp only at tail
        have chosenBody := Resume.ChosenBody.interrupt prov
        ev_rest
  | user => rw [phase] at tail; cases tail
  | parked context => rw [phase] at tail; cases tail
  | syscall saved => rw [phase] at tail; cases tail
  | interrupted saved code => rw [phase] at tail; cases tail
  | trapped trap => rw [phase] at tail; cases tail
  | starting context address => rw [phase] at tail; cases tail
  | exiting work => rw [phase] at tail; cases tail
  | exec => rw [phase] at tail; cases tail


/-! ## The kernel across the resume step -/

private theorem started_work {t : Task} {e w} (phase : t.phase = .blocked e w) :
    ({t with phase := .syscall e} : Task).exitWork = t.exitWork := by
  simp [Task.exitWork, phase]

/-- The recorded task of a returned retry keeps its (absent) exit work. The recorder no longer
checks the row's phase (lean-x86); the caller is live by `LinuxLemmas.ResumeCurrent.returns_live`. -/
private theorem returned_work {task : Task} {entry wait value} (alive : task.exitWork = none) :
    (Resume.returnedTask task entry wait value).exitWork = task.exitWork := by
  rw [alive]
  unfold Resume.returnedTask
  cases Errno.restartCode? value <;> simp [Task.exitWork]

/-- The kernel in which a chosen body runs keeps the child's fields and the mask rows. -/
theorem started_hold {tid : Tid} {base k : KernelData} {owner t e w}
    (prior : ResumeKillStep tid base k) (masks : MaskSteps.Rows k) (ready : Files.DeliveryReady k)
    (row : k.task? owner = some t) (phase : t.phase = .blocked e w) :
    KernelHold tid base (Resume.started k owner t e) := by
  refine ⟨(prior.trans (ResumeKillStep.tables (u := {k with current := some owner}) rfl rfl)).trans
    (ResumeKillStep.set (k := {k with current := some owner}) row _ rfl (started_work phase)), ?_, ?_⟩
  · apply (masks.tables (u := {k with current := some owner}) rfl rfl).set row
    exact ⟨id,(fun _ => by simp [Task.exitWork,phase]),fun _ _ mem _ => mem⟩
  · exact (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready

private theorem traced_kill {tid : Tid} {base k u : KernelData} {owner t e wait}
    (lead : ∀ t, base.task? tid = some t → t.process = tid.toProcessId)
    (prior : ResumeKillStep tid base k) (masks : MaskSteps.Rows k) (ready : Files.DeliveryReady k)
    (socks : OnlyVsockSockets k)
    (row : k.task? owner = some t) (phase : t.phase = .blocked e wait) (gate : GateWait wait)
    (trace : Resume.RetryTrace k u owner t e wait) : ResumeKillStep tid base u := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec release =>
    have hold := started_hold prior masks ready row phase
    rw [← src] at hold
    have acted := (body_kill lead gate pick hold.1 hold.2 ran).1
    have license := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksResume
      ProvableZdr.Gate.Proof.MaskSteps.release_ok) gate pick hold.2.2 (src ▸ socks) ran
    have recorded : ResumeKillStep tid base committed := by
      cases rec with
      | returns tid' task value current hit =>
        have live := LinuxLemmas.ResumeCurrent.returns_live gate pick.chosen (fun t' sel => by
          rw [src] at sel
          have now : (Resume.started k owner t e).currentTask? = some {t with phase := .syscall e} := by
            unfold KernelData.currentTask?
            simp [Resume.started, task?_setTask]
          cases now.symm.trans sel
          rfl) ran
        have alive : task.exitWork = none := live task (by
          unfold KernelData.currentTask?
          change mid.kernel.current.bind mid.kernel.task? = _
          rw [current]
          exact hit)
        exact acted.trans (ResumeKillStep.set hit _ rfl (returned_work alive))
      | blocked | exits => exact acted
    let final := {committed with current := Resume.restoredSelection k committed out}
    have moved : Resume.ReleaseOk wait.references final :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.ReleaseOk.moved) license
        (by cases rec <;> rfl) (by cases rec <;> rfl)
    have order : Resume.ReleaseOk (wait.releaseOrder final.openFileHeld) final := by
      rcases moved with vsock | plain
      · exact .inl vsock
      · exact .inr (fun f mem => plain f
          ((privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.releaseOrder_sub) gate _ mem))
    have quiet := Resume.releaseMany order release
    exact (recorded.trans (ResumeKillStep.tables (u := final) rfl rfl)).trans (ResumeKillStep.tables quiet.tasks quiet.processes)

private theorem run_value_events {k : KernelData} {answers cpu result} {body : SysM (BitVec 64)}
    (done : Syscalls.run k answers body cpu = .ok result) :
    ∃ v last, body.run { kernel := k, answers := answers, cpu := cpu } = .ok (v, last) ∧
      result.kernel = last.kernel ∧ result.events = last.events := by
  unfold Syscalls.run runOutcome at done
  cases eq : (Outcome.returns <$> body).run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have fields : result.kernel = ctx.kernel ∧ result.events = ctx.events := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [StateT.run_map] at eq
    cases inner : body.run { kernel := k, answers := answers, cpu := cpu } with
    | error stop => rw [inner] at eq; cases eq
    | ok pair =>
      obtain ⟨v, mid⟩ := pair
      rw [inner] at eq
      cases eq
      exact ⟨v, mid, rfl, fields⟩

theorem growing_both {α : Type} {P Q : KernelData → Prop} {op : SysM α}
    (stable : ∀ k id start count perms kind, P k → P (StackGrowth.grow k id start count perms kind))
    (keep : ∀ {ctx v last}, P ctx.kernel → op.run ctx = .ok (v,last) →
      Q last.kernel ∧ (NoExits ctx.events → NoExits last.events))
    {ctx last : Context} {v : α} (prior : P ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v,last)) :
    Q last.kernel ∧ (NoExits ctx.events → NoExits last.events) := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize hf : ctx.answers.length + 1 = fuel at ran
  generalize hk : ctx.kernel = k at ran prior
  generalize ha : ctx.answers = ans at ran
  clear hf hk ha
  induction fuel generalizing k ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran <;> first | exact ih _ (stable _ _ _ _ _ _ prior) _ ran | contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep (last := mid) (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) prior ok
    · contradiction

/-- A resume edge keeps the child's kill fields and emits no exit event. The child `tid` is in
its own process before the edge. -/
theorem resume_kill {s u : KernelState} {es : List Event} {owner : Tid} {answers} (mi : MachineInv s)
    {tid : Tid} (lead : ∀ t, s.external.task? tid = some t → t.process = tid.toProcessId)
    (step : Engine.step P s (.resume owner answers) = .next u es) :
    ResumeKillStep tid s.external u.external ∧ NoExits es := by
  obtain ⟨r, ran, ext, evs⟩ := resume_dispatch step
  obtain ⟨_,facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨v,last,body,kernel,events⟩ := run_value_events ran
  rw [ext, evs, kernel, events]
  unfold Syscalls.resume at body
  suffices res : ResumeKillStep tid s.external last.kernel ∧ (NoExits ([] : List Event) → NoExits last.events) by
    exact ⟨res.1, res.2 (by intro _ _; simp)⟩
  refine growing_both (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
    (Q := ResumeKillStep tid s.external) (fun g id start count perm kind held => ?_)
    (fun held run => ?_) ⟨.refl _,mi.sockets⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count perm kind),?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · unfold withDriverReleaseOnCompletion at run
    have tail := Transfers.run_get_bind run
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value,mid,act,tail⟩ := run_bind_ok tail
    have prior : ResumeKillStep tid s.external _ := ResumeKillStep.tables held.1.tasks held.1.processes
    have masks := (MaskSteps.Rows.of_fields mi.masks).tables held.1.tasks held.1.processes
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace safe held.2 (waits owner) act
    have done_ := traced_kill lead prior masks safe held.2 found phase (waits owner _ _ _ found phase) trace
    have evStep := resumeStep_noExits (waits owner) (fun t' e' w' b hit ph pick c r next src brun => by
      have hold := started_hold prior masks safe hit ph
      rw [← src] at hold
      exact (body_kill lead (waits owner _ _ _ hit ph) pick hold.1 hold.2 brun).2) act
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_,c,sweep,fin⟩ := run_bind_ok tail
      cases fin
      have quiet := Resume.Quiets.driver _ sweep
      exact ⟨done_.trans (ResumeKillStep.tables quiet.tasks quiet.processes),
        fun old => (Cleanup.OpenEvents.driver_events sweep) ▸ evStep old⟩
    · cases tail; exact ⟨done_, evStep⟩


/-! ## The child's transition on a resume edge -/

set_option quotPrecheck false
local notation "KillCallR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "DeliveredR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill
local notation "ExitsR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits
local notation "AliveR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive
local notation "DyingR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill

/-- Kept kill fields, no observed kill and no exit event give the child's transition. -/
theorem transition_of_killStep {s u : KernelState} {d es} {tid : Tid} {p : Process}
    (present : u.external.process? tid.toProcessId = some p)
    (kill : ResumeKillStep tid s.external u.external)
    (noCall : KillCallR tid ⟨s,d,u,es⟩ = false) (noExit : NoExits es) :
    ChildKillTransition tid ⟨s,d,u,es⟩ := by
  refine ⟨fun after => ⟨kill.alive after, noCall⟩, ?_, ?_, ?_⟩
  · intro after before
    have back : DyingR tid s = true := kill.dying after
    have was : DyingR tid s = false := before
    rw [was] at back
    cases back
  · intro delivery
    change (AliveR tid s && (DyingR tid u || _)) = true at delivery
    have empty : ExitsR tid ⟨s,d,u,es⟩ = [] :=
      (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.exits_empty_without_exit) tid _ noExit
    rw [empty] at delivery
    simp only [List.any_nil, Bool.or_false, Bool.and_eq_true] at delivery
    have hfalse : DyingR tid s = false :=
      (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.live_not_dying) delivery.1
    have back : DyingR tid s = true := kill.dying delivery.2
    rw [hfalse] at back
    cases back
  · intro core commitment
    exact kill.persists core commitment (by rw [present]; rfl)

/-- The observed call of a resume edge is the resumed task's saved call. PID 1's blocked calls
are not `kill` (`noBlockedKill`), so no resume edge is an observed kill. -/
theorem killCall_resume {s u : KernelState} {es : List Event} {owner : Tid} {answers} (tid : Tid)
    (noBlockedKill : ∀ t e w, s.external.task? pid1 = some t → t.phase = .blocked e w →
      (Engine.syscallNumber e.context).toNat ≠ 62) :
    KillCallR tid ⟨s, .resume owner answers, u, es⟩ = false := by
  change (Edge.call ⟨s, .resume owner answers, u, es⟩).any _ = false
  unfold Edge.call
  cases ht : s.external.task? owner with
  | none => simp [ht]
  | some t =>
    cases ph : t.phase <;> simp only [ht, ph, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
      Option.any_none, Option.pure_def, Option.any_some] <;> try rfl
    rename_i e w
    cases hc : owner == pid1
    · simp
    · have same : owner = pid1 := beq_iff_eq.mp hc
      subst same
      have ne := noBlockedKill t e w ht ph
      simp [ne]

/-- A resume edge keeps the child's kill fields, makes no observed kill and emits no exit
event, given that PID 1 never blocks in `kill`. -/
theorem resume_child_transition {s u : KernelState} {es : List Event} {owner : Tid} {answers}
    {tid : Tid} {p : Process} (mi : MachineInv s)
    (noBlockedKill : ∀ t e w, s.external.task? pid1 = some t → t.phase = .blocked e w →
      (Engine.syscallNumber e.context).toNat ≠ 62)
    (step : Engine.step P s (.resume owner answers) = .next u es)
    (retained : u.external.process? tid.toProcessId = some p) :
    ChildKillTransition tid ⟨s, .resume owner answers, u, es⟩ := by
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨kill, noExit⟩ := resume_kill mi (fun t hit => facts.leaders tid t hit) step
  exact transition_of_killStep retained kill (killCall_resume tid noBlockedKill) noExit

end ProvableZdr.Gate.Proof.KfSigkill
