import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalStage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

/-! # The child's statuses through its `exit_group` (231)

`Exit.group` by the lone child: the commit stages a group exit with the caller's `.exited` status
(`staged_good_when`); unless the reply yields, the caller's exit stages run in place, each one by
`advance_ok` (`FatalStage.lean`). Copy of the walks of `ReplyCurrentExitGroup.lean`
(`lone_runStages_rk`, `commit_rk`, `lone_group_rk`, `handler_231_rk`, `exit_group_rk`) with
`ConditionalStep L tid` and the exit report `EvOk` in place of `ResumeKillStep tid` and `KillFree`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

/-- Every exit of the child in `es` has a status good from a good `base`, published at `k` while
the group is present there. -/
def EvOk (L : Prop) (tid : Tid) (base k : KernelData) (es : List Event) : Prop :=
  ∀ st, Event.exit tid.toProcessId st ∈ es → Good L tid base → ConditionalStatus L st ∧
    ((k.process? tid.toProcessId).isSome = true →
      (k.process? tid.toProcessId).bind Process.exitStatus = some st)

namespace EvOk
variable {L : Prop} {tid : Tid}

theorem nil (base k : KernelData) : EvOk L tid base k [] := fun _ mem => by cases mem

theorem append {base k : KernelData} {xs ys : List Event} (a : EvOk L tid base k xs)
    (b : EvOk L tid base k ys) : EvOk L tid base k (xs ++ ys) := by
  intro st mem
  rcases List.mem_append.mp mem with m | m
  · exact a st m
  · exact b st m

/-- A later step keeps the report. -/
theorem step {base k u : KernelData} {es : List Event} (h : EvOk L tid base k es)
    (pk : ConditionalStep L tid base k) (ku : ConditionalStep L tid k u) : EvOk L tid base u es := by
  intro st mem gb
  obtain ⟨gs, pub⟩ := h st mem gb
  have gk := pk.good gb
  exact ⟨gs, fun pres => ku.published gk st (pub (ku.group gk pres)) pres⟩

/-- An earlier start keeps the report. -/
theorem back {a b k : KernelData} {es : List Event} (h : EvOk L tid b k es)
    (ab : ConditionalStep L tid a b) : EvOk L tid a k es :=
  fun st mem ga => h st mem (ab.good ga)

end EvOk

/-- `forIn` over a context invariant (a copy of `RcExitGroup.loop_ctx`). -/
private theorem loop_ctx {α : Type} {I : Context → Prop} (items : List α)
    (f : α → PUnit → SysM (ForInStep PUnit))
    (each : ∀ x ∈ items, ∀ {ctx last : Context} {v}, I ctx → (f x ⟨⟩).run ctx = .ok (v, last) → I last)
    {ctx last : Context} {v : PUnit} (holds : I ctx)
    (ran : (forIn items ⟨⟩ f).run ctx = .ok (v, last)) : I last := by
  induction items generalizing ctx with
  | nil =>
    simp only [List.forIn_nil] at ran
    cases ran
    exact holds
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step, mid, first, rest⟩ := run_bind_ok ran
    have next := each x (List.mem_cons_self ..) holds first
    cases step with
    | done b => cases rest; exact next
    | yield b => exact ih (fun y mem => each y (List.mem_cons_of_mem _ mem)) next rest

/-- Stack-growth retries with the value (a copy of `retry_exit` with the conclusion on the value and
the last context). -/
private theorem retry_val {α : Type} {P : KernelData → Prop} {E : List Event → Prop}
    {Q : α → KernelData → List Event → Prop} {body : SysM α}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last v}, P ctx.kernel → E ctx.events → body.run ctx = .ok (v, last) →
      Q v last.kernel last.events)
    {ctx last : Context} {v : α} (holds : P ctx.kernel) (old : E ctx.events)
    (ran : (growingStacks body).run ctx = .ok (v, last)) : Q v last.kernel last.events := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran holds
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (grows _ _ _ _ _ _ holds) _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact @keep ⟨state, answers, ctx.events, some [], ctx.cpu⟩ mid val holds old accepted
    · contradiction

/-- The lone child's stages: its fields, and the exits they report. -/
theorem lone_runStages_g {L : Prop} {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (lead0 : task.process = tid.toProcessId)
    {stages : List Task.ExitStage} {clear : Option Bool} {ctx last : Context} {v : Unit}
    (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Exit.runStages tid stages clear).run ctx = .ok (v, last)) :
    ConditionalStep L tid ctx.kernel last.kernel ∧ Departs s last.kernel ∧ OnlyVsockSockets last.kernel ∧
      ∃ es, last.events = ctx.events ++ es ∧ EvOk L tid ctx.kernel last.kernel es := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, mid, looped, tail⟩ := run_bind_ok ran
  cases tail
  refine loop_ctx (I := fun g => ConditionalStep L tid ctx.kernel g.kernel ∧ Departs s g.kernel ∧
      OnlyVsockSockets g.kernel ∧ ∃ es, g.events = ctx.events ++ es ∧ EvOk L tid ctx.kernel g.kernel es)
    _ _ (fun due _ c l v inv body => ?_)
    ⟨.refl _, departs, sockets, [], (List.append_nil _).symm, EvOk.nil _ _⟩ looped
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work heq
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      obtain ⟨cur, got, exiting⟩ : ∃ cur, c.kernel.task? tid = some cur ∧
          cur.phase = .exiting work := by
        cases found : c.kernel.task? tid with
        | none => rw [found] at heq; cases heq
        | some cur =>
          rw [found] at heq
          simp only [Option.bind_some] at heq
          refine ⟨cur, rfl, ?_⟩
          unfold Task.exitWork at heq
          split at heq
          · rename_i w ph; cases heq; exact ph
          · cases heq
      have selected := Departs.select c.kernel tid lone.child (fun t e f ph => by
        obtain rfl := Option.some.inj (got.symm.trans f)
        rw [exiting] at ph
        cases ph)
      obtain ⟨⟨reached, _⟩, socks⟩ := lone.stage
        (ctx := { c with kernel := { c.kernel with current := some tid } })
        (inv.2.1.trans selected) (fun id sock g => inv.2.2.1 id sock g) rfl got exiting advanced
      obtain ⟨old', was, _, _, same, _⟩ := inv.2.1.tasks tid cur got
      obtain rfl : task = old' := Option.some.inj (lone.found.symm.trans was)
      have grp : cur.process ≠ .namespaceInit := same ▸ lone.group
      have lead : cur.process = tid.toProcessId := by
        first | (rw [same]; exact lead0) | (rw [← same]; exact lead0)
      have parents : ∀ pid g, ({ c.kernel with current := some tid } : KernelData).process? pid = some g →
          g.parentThread ≠ some tid := fun pid g row => by
        obtain ⟨g0, was0, _, parent⟩ := inv.2.1.groups _ _ row
        rw [parent]
        exact lone.parents pid g0 was0
      obtain ⟨step, more, evs, rep⟩ := advance_ok (L := L)
        (ctx := { c with kernel := { c.kernel with current := some tid } })
        (fun id sock g => inv.2.2.1 id sock g) rfl got exiting lead grp parents advanced
      have entry : ConditionalStep L tid c.kernel ({ c.kernel with current := some tid } : KernelData) :=
        .tables rfl rfl
      have mid : ConditionalStep L tid ctx.kernel ({ c.kernel with current := some tid } : KernelData) :=
        inv.1.trans entry
      obtain ⟨es, evc, okc⟩ := inv.2.2.2
      refine ⟨mid.trans step, reached, socks, es ++ more, ?_, ?_⟩
      · rw [evs]
        show c.events ++ more = _
        rw [evc, List.append_assoc]
      · refine (okc.step inv.1 (entry.trans step)).append ?_
        intro st mem gb
        obtain ⟨gs, pub⟩ := rep st mem
        exact ⟨gs (mid.good gb), pub⟩
    · cases body; exact inv
  · cases body; exact inv

/-- Committing the group exit with the caller's `.exited` status. -/
private theorem commit_g {L : Prop} {tid : Tid} {ctx last : Context} {pid : ProcessId} {n : Nat}
    {members : List (Tid × Task)} (other : tid ≠ pid1) (lead : LeaderT tid ctx.kernel)
    (present : (ctx.kernel.task? tid).isSome = true)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid (.exited n)).run
      ctx = .ok (members, last)) :
    ConditionalStep L tid ctx.kernel last.kernel ∧ last.events = ctx.events := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    refine ⟨(staged_good_when other chosen lead ?_ ?_).trans (.tables rfl rfl), rfl⟩
    · intro _ _; trivial
    · intro _ _; exact present

/-- `Exit.group` by the lone child `tid`, from a kernel with the base's tables. -/
theorem lone_group_g {L : Prop} {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (lead0 : task.process = tid.toProcessId)
    {status : BitVec 32} {ctx last : Context} {out : Outcome}
    (start : Quiet s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid)
    (ran : (Exit.group status).run ctx = .ok (out, last)) :
    out = .exits ∧ ConditionalStep L tid ctx.kernel last.kernel ∧
      ∃ es, last.events = ctx.events ++ es ∧ EvOk L tid ctx.kernel last.kernel es := by
  have lookup (t : Tid) : ctx.kernel.task? t = s.task? t := by
    simp only [KernelData.task?, start.tasks]
  unfold Exit.group at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by
    simpa [KernelData.currentTask?, current, lookup, lone.found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok _ =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨members, c4, committed, ran⟩ := run_bind_ok ran
    obtain ⟨memEq, departs⟩ := Departs.commitGroup committed
    obtain ⟨commitG, events4⟩ := commit_g (L := L) (tid := tid) lone.child
      (fun t hit => by rw [lookup, lone.found] at hit; cases hit; exact lead0)
      (by rw [lookup, lone.found]; rfl) committed
    have copied := (Files.commit_group_frame committed).2
    have socks4 : OnlyVsockSockets c4.kernel := fun id sock got =>
      sockets id sock (by simpa only [KernelData.socket?, copied.sockets] using got)
    have reached4 : Departs s c4.kernel := (Departs.of_quiet start).trans departs
    -- the rest of the body, from the committed kernel `c4`
    suffices rest : out = .exits ∧ ConditionalStep L tid c4.kernel last.kernel ∧
        ∃ es, last.events = c4.events ++ es ∧ EvOk L tid c4.kernel last.kernel es by
      obtain ⟨o, g, es, e, ok⟩ := rest
      exact ⟨o, commitG.trans g, es, by rw [e, events4], ok.back commitG⟩
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    have ev5 : c5.events = c4.events := RcExitGroup.keepYield asked
    split at ran
    · obtain ⟨_, c6, set, tail⟩ := run_bind_ok ran
      cases set
      cases tail
      refine ⟨rfl, by rw [← same5]; exact .tables rfl rfl, [], ?_, EvOk.nil _ _⟩
      show c5.events = c4.events ++ []
      rw [ev5, List.append_nil]
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have reached6 : Departs s c6.kernel := by rw [same6, same5]; exact reached4
      have socks6 : OnlyVsockSockets c6.kernel := by rw [same6, same5]; exact socks4
      have ev6 : c6.events = c4.events := by rw [RcExitGroup.keepLastHolder _ _ read, ev5]
      have others : ∀ x ∈ c5.kernel.tasks.toList,
          (x.fst != tid && members.any fun m => m.fst == x.fst) = false := by
        intro x _
        by_cases self : x.fst = tid
        · simp [self]
        · have none : (members.any fun m => m.fst == x.fst) = false := by
            apply List.any_eq_false.mpr
            rintro ⟨a, b⟩ mem
            rw [memEq] at mem
            unfold KernelData.threadsInOrder at mem
            obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
            have was : s.task? a = some b := by
              rw [← lookup]
              simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
                Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
            have same : b.process = task.process := by simpa using grouped
            rcases lone.alone a b was with mine | isInit
            · subst mine
              simp only [beq_iff_eq]
              exact fun eq => self eq.symm
            · obtain ⟨init, initFound, _, _, apart⟩ := lone.init
              subst isInit
              obtain rfl : init = b := Option.some.inj (initFound.symm.trans was)
              exact (apart same).elim
          simp [none]
      have finish : ∀ {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome},
          Departs s c.kernel → OnlyVsockSockets c.kernel → c.kernel = c4.kernel →
          c.events = c4.events →
          (∀ x r, (x.fst != tid && members.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit)) →
          (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l) →
          o = .exits ∧ ConditionalStep L tid c4.kernel l.kernel ∧
            ∃ es, l.events = c4.events ++ es ∧ EvOk L tid c4.kernel l.kernel es := by
        intro clear f c l o reached socks same evs idle body
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨arrived, _, _, es, evs7, ok7⟩ := lone_runStages_g (L := L) lone lead0 reached socks staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        rw [← same, ← evs]
        refine ⟨rfl, ?_⟩
        refine loop_ctx (I := fun g => ConditionalStep L tid c.kernel g.kernel ∧
            ∃ es, g.events = c.events ++ es ∧ EvOk L tid c.kernel g.kernel es) _ _
          (fun x mem c l v inv step => ?_) ⟨arrived, es, evs7, ok7⟩ looped
        rw [idle x ⟨⟩ (others x mem)] at step
        cases step
        exact inv
      have same64 : c6.kernel = c4.kernel := by rw [same6, same5]
      -- lean-x86: the last holder is read as a `LastHolderChoice` (its admission check
      -- is part of the read), so the stages run with no further split (as RcExitGroup).
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish reached6 socks6 same64 ev6
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

/-- `exit_group` (231) by the lone child `owner`: it exits, and an exit of its group it reports has
a status good from a good source, published while the group is present. -/
theorem handler_231_g {L : Prop} {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r}
    {task : Task} (selected : k.current = some owner) (lone : Lone k owner task)
    (lead0 : task.process = owner.toProcessId) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) :
    ConditionalStep L owner k r.kernel ∧ r.outcome = .exits ∧ EvOk L owner k r.kernel r.events := by
  have body : ∀ {last out}, (growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))).run
      {kernel := k, answers, cpu} = .ok (out, last) →
      out = .exits ∧ ConditionalStep L owner k last.kernel ∧ EvOk L owner k last.kernel last.events :=
    fun run => retry_val (P := fun g => Quiet k g ∧ OnlyVsockSockets g)
      (E := fun es => es = [])
      (Q := fun o g es => o = .exits ∧ ConditionalStep L owner k g ∧ EvOk L owner k g es)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
      (fun {c l v} held evs stage => by
        have frame : ConditionalStep L owner k c.kernel := .tables held.1.tasks held.1.processes
        obtain ⟨o, g, es, e, ok⟩ := lone_group_g (L := L) lone lead0 held.1 held.2
          (held.1.current.trans selected) stage
        rw [evs, List.nil_append] at e
        exact ⟨o, frame.trans g, e ▸ ok.back frame⟩)
      ⟨.refl _, sockets⟩ rfl run
  obtain ⟨last, run, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events
    (body := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ran
  obtain ⟨o, _, ok⟩ := body run
  have kernel := dispatch_rel (R := fun u => ConditionalStep L owner k u ∧ EvOk L owner k u r.events)
    (post := fun _ => True) (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32)))
    rfl (fun {l v} run' => by
      obtain ⟨o', g', ok'⟩ := body run'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (run'.symm.trans run))
      exact ⟨⟨g', events ▸ ok'⟩, trivial⟩)
    (fun {u u'} m q => by
      refine ⟨m.1.trans (.tables q.tasks q.processes), fun st mem gb => ?_⟩
      obtain ⟨gs, pub⟩ := m.2 st mem gb
      have same : u'.process? owner.toProcessId = u.process? owner.toProcessId := by
        simp only [KernelData.process?, q.processes]
      rw [same]
      exact ⟨gs, pub⟩) ran
  exact ⟨kernel.1.1, o, kernel.1.2⟩

/-- `exit_group` (231) at a reached reply: PID 1 never issues it, so the caller is the lone child,
the domain's child `tid`, which leads its group. -/
theorem exit_group_g {h s w answers t r} {tid : Tid} {L : Prop} (inv : Invariant installed h s w)
    (mi : MachineInv s) (leaders : Procs.TaskLeaders s.external) (dom : ProcessDomain s.external (some tid))
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    t = tid ∧ ConditionalStep L tid s.external r.kernel ∧ r.outcome = .exits ∧
      EvOk L tid s.external r.kernel r.events := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain rfl : t = tid := by
    rcases dom.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Option.isSome_of_eq_some found)) with one | other
    · exact absurd one child
    · exact Option.some.inj other
  rw [number] at ran
  exact ⟨rfl, handler_231_g current (ChildCases.loneChild inv mi found child) (leaders t _ found)
    mi.sockets ran⟩

end ProvableZdr.Gate.Proof.KfSigkill
