import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PassiveWait
import ProvableZdr.Gate.Proof.Machine.Extra.RetryNormal
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.HiddenPhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # A parked PID-1 entry keeps its wait family: the induction

`WaitKinds.lean` without the global premises. `blocked_induction_when` reads the machine invariant
and PID 1's phase across another task's call at each state from a fact `Q` that passes to the source
of each edge; `blocked_induction_src` takes `Q := SourceFacts`, with
`PhaseWindows.hidden_phase_src`. `WaitKinds.lean` keeps the main proof's statements. Nothing here reads
the global history induction. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts Pid1OpenSites.Launch

inductive RetryFamily | wait4 | sleep

namespace RetryFamily

def number : RetryFamily → BitVec 64
  | .wait4 => 61
  | .sleep => 230

def holds : RetryFamily → Wait → Prop
  | .wait4, .child .. | .sleep, .sleep _ => True
  | _, _ => False

private def op : RetryFamily → RawArguments → SysM Syscalls.Outcome
  | .wait4 => Wait4.execute
  | .sleep => fun a => Time.Nanosleep.execute (.decode a)

private theorem route (kind : RetryFamily) : catalog.lookup kind.number = some (fun raw => growingStacks (kind.op raw)) := by
  cases kind <;> rfl

private def Report (kind : RetryFamily) (out : Syscalls.Outcome) (k : KernelData) : Prop :=
  (∃ v, out = .returns v) ∨ (out = .blocked ∧ ∃ tid t e w, k.current = some tid ∧ k.task? tid = some t ∧
    t.phase = .blocked e w ∧ kind.holds w)

private def Forms (kind : RetryFamily) (a : SysM Syscalls.Outcome) : Prop :=
  ∀ {ctx last : Context} {out}, a.run ctx = .ok (out,last) → kind.Report out last.kernel

private theorem Forms.bind {kind} {α : Type} (a : SysM α) {tail : α → SysM Syscalls.Outcome}
    (next : ∀ x, Forms kind (tail x)) : Forms kind (a >>= tail) := by
  intro c last out ran
  obtain ⟨x,mid,_,r⟩ := Attempt.run_bind_ok ran
  exact next x r

private theorem Forms.block {kind w} (h : kind.holds w) : Forms kind (Syscalls.block w) := by
  intro c last out ran
  obtain ⟨eq,tid,t,e,sel,found,phase,update⟩ := Attempt.block_run_frame ran
  rw [update]
  exact .inr ⟨eq,tid,{t with phase := .blocked e w},e,w,sel,by simp [task?_setTask],rfl,h⟩

private theorem Forms.returns (kind : RetryFamily) (v : BitVec 64) : Forms kind (pure (.returns v)) := by
  rintro _ _ _ ⟨⟩
  exact .inl ⟨_,rfl⟩

private theorem Forms.throws (kind : RetryFamily) (err : Stop) : Forms kind (throw err) := by rintro _ _ _ ⟨⟩

local macro "form_step" : tactic => `(tactic| first
  | with_reducible apply Forms.returns
  | with_reducible apply Forms.throws
  | with_reducible refine Forms.bind _ (fun _ => ?_)
  | dsimp only
  | split)

private theorem forms (kind : RetryFamily) (raw : RawArguments) : Forms kind (kind.op raw) := by
  cases kind with
  | sleep =>
    unfold op Time.Nanosleep.execute
    repeat' first | form_step
    all_goals apply Forms.block; trivial
  | wait4 =>
    have scan (target addr usage nohang) : Forms .wait4
        ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
      intro ctx last out ran
      cases Procs.WaitCall.scan ran with
      | unchanged v _ => exact .inl ⟨v,rfl⟩
      | reaped v _ _ _ _ _ _ _ _ _ => exact .inl ⟨v,rfl⟩
      | parked step => exact Forms.block (kind := .wait4) (w := .child target addr usage) trivial step
    unfold op Wait4.execute
    repeat' first | with_reducible exact scan _ _ _ _ | form_step

private theorem issued {k : KernelData} {answers cpu raw r} (kind : RetryFamily)
    (dispatch : Syscalls.execute k kind.number raw answers cpu = .ok r) : kind.Report r.outcome r.kernel := by
  by_cases blocked : r.outcome = .blocked
  · obtain ⟨c,last,_,body,eq⟩ := blocked_catalog_body (op := kind.op) kind.route dispatch blocked
    rw [blocked,eq]
    exact kind.forms raw body
  · obtain ⟨last,body,_,_,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release kind.route dispatch
    have result := KernelFrame.stack_retries (Q := fun out k => kind.Report out k)
      (fun _ ran => kind.forms raw ran) body
    exact .inl (result.resolve_right (fun bad => blocked bad.1))

private theorem blocked_current {s u : KernelState} {es} {r : Result} (how : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : r.kernel.current = some pid1 := by
  apply Classical.byContradiction
  intro off
  have ne : (r.kernel.current == some pid1) = false := beq_eq_false_iff_ne.mpr off
  simp only [Engine.completeSyscall,Rseq.guardTransition,how,ne,Bool.and_false,Bool.false_eq_true,ite_false,
    bne, Bool.not_false,ite_true] at done_
  repeat' first | contradiction | split at done_

theorem on_reply {h s w a u es t entry wait} (kind : RetryFamily) (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some pid1) (step : Engine.step P s (.reply a) = .next u es)
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (nr : Engine.syscallNumber entry.context = kind.number) : kind.holds wait := by
  obtain ⟨old,hit,pending | ⟨_,blocked⟩ | ⟨_,intr⟩⟩ := Wire.carried_before_block (Pid1Phase.reply inv mi step) found phase
  · obtain ⟨p,atCall,_,entryEq⟩ := pendingSyscall?_of current hit pending
    obtain ⟨r,dispatch,finish⟩ := Attempt.reply_exec atCall (mi.seccomp _ _ (Attempt.ref_task p).1) step
    have init := (Fields.Pid1.replyHandler inv mi p atCall dispatch).1
    rw [entryEq,nr] at dispatch
    rcases kind.issued dispatch with ⟨v,ret⟩ | ⟨how,tid,b,e,w',sel,row,parked,shape⟩
    · have user := (Cleanup.completed_reply_value ret (fun _ h => init.quiet.not_pending h) finish).1
      simp [found,phase] at user
    · cases Option.some.inj (sel.symm.trans (blocked_current how finish))
      have observed := ((privconst% ProvableZdr.Gate.Contracts.Wire.ReadReply ProvableZdr.Gate.Contracts.Wire.block_observed)
        how row parked finish).1
      have eq : Task.Phase.blocked entry wait = .blocked e w' := by simpa [found,phase] using observed
      exact (Task.Phase.blocked.inj eq).2 ▸ shape
  · obtain ⟨_,procs⟩ := mi.procs
    exact (Procs.blocked_off_current procs.tasks hit blocked current).elim
  · exact (mi.pid1Ctx.not_interrupted hit intr).elim

theorem on_retry {h s w a u es t entry wait} (kind : RetryFamily) (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume pid1 a) = .next u es)
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (before : ∀ {old w}, s.external.task? pid1 = some old → old.phase = .blocked entry w → kind.holds w) :
    kind.holds wait := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨g,m,old,en,original,pre,post,hit,was,_,trace,_⟩ := Resume.resume_trace_full
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets
    (fun t e w => facts.waits pid1 t e w) ran
  obtain ⟨old',hit',pend | ⟨_,blocked⟩ | ⟨_,intr⟩⟩ := Wire.carried_before_block (Pid1Phase.resume inv mi step) found phase
  all_goals cases Option.some.inj (hit.symm.trans hit')
  · rw [was] at pend; contradiction
  · obtain ⟨rfl,_⟩ := Task.Phase.blocked.inj (was.symm.trans blocked)
    have shape := before hit was
    have row : m.task? pid1 = some t := by
      change r.kernel.task? pid1 = some t at found
      simpa only [KernelData.task?,post.tasks] using found
    cases kind <;> cases original <;> try cases shape
    · have eq := Extra.KernelStop.retryTrace_child_wait trace row phase
      rw [eq]; trivial
    · exact (Extra.KernelStop.retryTrace_sleep_no_block trace row phase).elim
  · rw [was] at intr; contradiction

end RetryFamily

/-- What `blocked_induction_when` reads at each state of the history: a fact `Q` that passes to the
source of each edge and gives the machine invariant and PID 1's phase across another task's call. -/
structure BlockedQ (Q : List Edge → KernelState → Prop) : Prop where
  down : ∀ {h : List Edge} {e : Edge}, Q (h ++ [e]) e.after → Q h e.before
  machine : ∀ {h s}, Q h s → MachineInv s
  hidden : ∀ {h w} {e : Edge}, Q h e.before → Invariant installed h e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    outstandingChild h ≠ none → Control.scrubContext e.before = none → ChildDecision e →
    ∀ t, e.before.external.task? pid1 = some t →
      ∃ t', e.after.external.task? pid1 = some t' ∧ t'.phase = t.phase

/-- The source facts, with `PhaseWindows.hidden_phase_src`. -/
theorem BlockedQ.src : BlockedQ (fun h s => SourceFacts h s) :=
  ⟨fun q => Sub.Kept.src_prefix q rfl, fun q => q.machine,
    fun q inv step _ hidden acting => PhaseWindows.hidden_phase_src inv q step hidden acting⟩

/-- The main proof's global premises, at every invariant state. -/
theorem BlockedQ.ofInv (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (hidden : ChildStepHiddenParentFrame) : BlockedQ (fun h s => ∃ w, Invariant installed h s w) :=
  ⟨fun {h e} ⟨_, later⟩ => by
      obtain ⟨v, arch⟩ := later.prefix h.length e (by simp)
      exact ⟨v, by simpa using arch⟩,
    fun ⟨_, inv⟩ => machine inv,
    fun {_ _ e} _ inv step child hid acting => (hidden (e := e) ⟨e, 0⟩ inv (machine inv) step child hid acting).1⟩

/-- `blocked_induction` with its per-state inputs from `BlockedQ Q`. -/
theorem blocked_induction_when {number : BitVec 64} {property : Wait → Prop}
    {Q : List Edge → KernelState → Prop} (facts : BlockedQ Q)
    (issued : ∀ {h s w a u es t entry wait}, Q h s → Invariant installed h s w → MachineInv s →
      s.external.current = some pid1 → Engine.step P s (.reply a) = .next u es → u.external.task? pid1 = some t →
      t.phase = .blocked entry wait → Engine.syscallNumber entry.context = number → property wait)
    (retried : ∀ {h s w a u es t entry wait}, Q h s → Invariant installed h s w → MachineInv s →
      Engine.step P s (.resume pid1 a) = .next u es → u.external.task? pid1 = some t →
      t.phase = .blocked entry wait →
      (∀ {old reason}, s.external.task? pid1 = some old → old.phase = .blocked entry reason → property reason) →
      property wait)
    {h s w t entry wait} (inv : Invariant installed h s w) (q : Q h s) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) (nr : Engine.syscallNumber entry.context = number) : property wait := by
  revert t entry wait
  induction inv.reached generalizing w with
  | boot ok loaded =>
    intro t entry wait found phase nr
    obtain ⟨_,hit,atBoot⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (hit.symm.trans found)
    rw [phase] at atBoot
    contradiction
  | @snoc h s d u es reach step ih =>
    let e := Edge.mk s d u es
    obtain ⟨cursor,arch⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s cursor := by simpa [e] using arch
    have qs : Q h s := facts.down (e := e) q
    have mi := facts.machine qs
    intro t entry wait found phase nr
    by_cases reply : ∃ a, d = .reply a ∧ s.external.current = some pid1
    · obtain ⟨a,rfl,sel⟩ := reply
      exact issued qs src mi sel step found phase nr
    by_cases retry : ∃ a, d = .resume pid1 a
    · obtain ⟨a,rfl⟩ := retry
      exact retried qs src mi step found phase (fun old blocked => ih src qs old blocked nr)
    obtain ⟨_,old,blocked⟩ := passive_wait_before_on src mi
      (fun child hidden acting => facts.hidden (e := e) qs src step child hidden acting) step found phase
      (fun a eq current => reply ⟨a,eq,current⟩) (fun a eq => retry ⟨a,eq⟩)
    exact ih src qs old blocked nr

/-! ## On the source facts -/

/-- `blocked_induction` at a state with source facts. -/
theorem blocked_induction_src {number : BitVec 64} {property : Wait → Prop}
    (issued : ∀ {h s w a u es t entry wait}, SourceFacts h s → Invariant installed h s w → MachineInv s →
      s.external.current = some pid1 → Engine.step P s (.reply a) = .next u es → u.external.task? pid1 = some t →
      t.phase = .blocked entry wait → Engine.syscallNumber entry.context = number → property wait)
    (retried : ∀ {h s w a u es t entry wait}, SourceFacts h s → Invariant installed h s w → MachineInv s →
      Engine.step P s (.resume pid1 a) = .next u es → u.external.task? pid1 = some t →
      t.phase = .blocked entry wait →
      (∀ {old reason}, s.external.task? pid1 = some old → old.phase = .blocked entry reason → property reason) →
      property wait)
    {h s w t entry wait} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) (nr : Engine.syscallNumber entry.context = number) : property wait :=
  blocked_induction_when BlockedQ.src issued retried inv src found phase nr

namespace RetryFamily

/-- `RetryFamily.of_history` at a state with source facts. -/
theorem of_history_src (kind : RetryFamily) {h s w t entry wait} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (nr : Engine.syscallNumber entry.context = kind.number) : kind.holds wait :=
  blocked_induction_src (fun _ inv mi sel st hit ph nr => kind.on_reply inv mi sel st hit ph nr)
    (fun _ inv mi st hit ph prior => kind.on_retry inv mi st hit ph @prior) inv src found phase nr

end RetryFamily

theorem wait4_retry_reason_src {h s w t en wait} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en wait)
    (nr : (Engine.syscallNumber en.context).toNat = 61) :
    ∃ target addr usage, wait = .child target addr usage := by
  have shape := RetryFamily.of_history_src .wait4 inv src found phase (BitVec.eq_of_toNat_eq nr)
  cases wait <;> first | exact ⟨_,_,_,rfl⟩ | cases shape

theorem sleep_retry_reason_src {h s w t en wait} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en wait)
    (nr : (Engine.syscallNumber en.context).toNat = 230) :
    ∃ timer, wait = .sleep timer := by
  have shape := RetryFamily.of_history_src .sleep inv src found phase (BitVec.eq_of_toNat_eq nr)
  cases wait <;> first | exact ⟨_,rfl⟩ | cases shape

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
