import ProvableZdr.Gate.Proof.Sub.ChildFit.Dispatch
import ProvableZdr.Gate.Proof.Sub.ChildFit.FitAt
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

/-!
# The child's `exit_group` emits no socket output and keeps the NSM log

`exit_group` 231 of a gate child commits its group's exit and, unless the reply yields, runs the
exit stages of its threads in place (`Exit.group`). The caller is the lone child (`Walk.Lone`):
its group has no other thread, so only the caller's stages run.

* The exit code's kernel frame is `Departs` (`Walk.Lone.exitGroup`).
* The commit and the reads keep `Rest` and the events (`Rest.commitGroup`, `Still`).
* Each stage keeps `Side` and appends only silent events (`stage_side`) from a `Fit` kernel whose
  selected task is outside init's group and parents no group (`Ready`). `Fit` at a stage comes
  from `Fit` at the call's kernel with `Side` and `Departs` since (`Side.keeps`, `Fit.keeps`).

`exitGroupPiece : Pid1HoldsSockets → ChildCallQuiet 231`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Sub.ChildFit

variable {T : FileTableId}

namespace GroupWalk

/-- `Lone` survives a step that keeps the tasks and the groups. -/
theorem lone_quiet {s u : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (quiet : Quiet s u) : Lone u tid task where
  child := lone.child
  found := by simpa only [KernelData.task?, quiet.tasks] using lone.found
  group := lone.group
  alone := fun other t got =>
    lone.alone other t (by simpa only [KernelData.task?, quiet.tasks] using got)
  init := by
    obtain ⟨init, found, holds, differs, apart⟩ := lone.init
    exact ⟨init, by simpa only [KernelData.task?, quiet.tasks] using found, holds, differs, apart⟩
  parents := fun pid g got =>
    lone.parents pid g (by simpa only [KernelData.process?, quiet.processes] using got)

/-- A loop whose every step keeps a fact of the context. -/
theorem loop_ctx {α : Type} {I : Context → Prop} (items : List α)
    (f : α → PUnit → SysM (ForInStep PUnit))
    (each : ∀ x ∈ items, ∀ {ctx last : Context} {v}, I ctx →
      (f x ⟨⟩).run ctx = .ok (v, last) → I last)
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

private theorem still_discard {α : Type} {op : SysM α} (h : Still op) : Still (discard op) := by
  intro ctx last v ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error _ => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped
    cases mapped
    exact h inner

theorem yieldChoice : Still Exit.YieldChoice.read := by
  unfold Exit.YieldChoice.read readIfNext peekAnswer?
  repeat' first | with_reducible exact still_discard Still.answer | still_step

theorem lastHolderChoice (externalUser : Bool) (holders : List Tid) :
    Still (Exit.LastHolderChoice.read externalUser holders) := by
  unfold Exit.LastHolderChoice.read
  repeat' still_step

/-- Reached from the call's kernel `b` by the group's exit code: `Departs`, `Side`, sockets that
are all vsock, and only silent events since `c0`. -/
structure Went (T : FileTableId) (b : KernelData) (c0 c : Context) : Prop where
  departs : Departs b c.kernel
  side : Side T b c.kernel
  sockets : OnlyVsockSockets c.kernel
  emits : Emits c0 c

/-- A step that keeps the kernel and the events. -/
theorem Went.still {b : KernelData} {c0 c d : Context} (went : Went T b c0 c)
    (kernel : d.kernel = c.kernel) (events : d.events = c.events) : Went T b c0 d :=
  ⟨kernel ▸ went.departs, kernel ▸ went.side, kernel ▸ went.sockets,
    went.emits.trans (.of_eq events)⟩

/-- The stages of the lone child, from a kernel reached from a `Fit` kernel `b`. -/
theorem stages_went {b : KernelData} {tid : Tid} {task : Task} (lone : Lone b tid task)
    (fit : Fit T b) {stages : List Task.ExitStage} {clear : Option Bool} {c0 ctx last : Context}
    {v : Unit} (went : Went T b c0 ctx)
    (ran : (Exit.runStages tid stages clear).run ctx = .ok (v, last)) : Went T b c0 last := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, mid, looped, tail⟩ := run_bind_ok ran
  cases tail
  refine loop_ctx (I := Went T b c0) _ _ (fun due _ c l v inv body => ?_) went looped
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
      have departs : Departs b { c.kernel with current := some tid } := inv.departs.trans selected
      have side : Side T b { c.kernel with current := some tid } := inv.side.trans ⟨rfl, rfl, rfl⟩
      have fit' : Fit T { c.kernel with current := some tid } :=
        fit.keeps (side.keeps departs) (fun other chosen => by
          obtain rfl : tid = other := Option.some.inj chosen
          exact lone.child)
      have ready : Ready { c.kernel with current := some tid } := by
        intro other t chosen found
        obtain rfl : tid = other := Option.some.inj chosen
        obtain ⟨old, was, _, _, group, _⟩ := departs.tasks tid t found
        obtain rfl : task = old := Option.some.inj (lone.found.symm.trans was)
        refine ⟨group ▸ lone.group, fun pid g got => ?_⟩
        obtain ⟨g1, was1, _, parent⟩ := departs.groups pid g got
        rw [parent]
        exact lone.parents pid g1 was1
      obtain ⟨⟨reached, _⟩, socks⟩ := lone.stage
        (ctx := { c with kernel := { c.kernel with current := some tid } })
        departs (fun id sock g => inv.sockets id sock g) rfl got exiting advanced
      obtain ⟨side2, emits2⟩ := stage_side
        (ctx := { c with kernel := { c.kernel with current := some tid } }) fit' ready advanced
      exact ⟨reached, side.trans side2, socks, inv.emits.trans ((Emits.of_eq rfl).trans emits2)⟩
    · cases body; exact inv
  · cases body; exact inv

set_option maxHeartbeats 800000 in
/-- `exit_group` of the lone child from a `Fit` kernel: `Departs`, `Side` and only silent
events. -/
theorem group_went {b : KernelData} {tid : Tid} {task : Task} (lone : Lone b tid task)
    (fit : Fit T b) {status : BitVec 32} {ctx last : Context} {out : Outcome}
    (base : ctx.kernel = b) (sockets : OnlyVsockSockets b) (current : b.current = some tid)
    (ran : (Exit.group status).run ctx = .ok (out, last)) : Went T b ctx last := by
  subst base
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
    simpa [KernelData.currentTask?, current, lone.found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok permitted =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨members, c4, committed, ran⟩ := run_bind_ok ran
    obtain ⟨memEq, departs4⟩ := Departs.commitGroup committed
    obtain ⟨rest4, events4⟩ := Rest.commitGroup committed
    have copied := (Files.commit_group_frame committed).2
    have went4 : Went T ctx.kernel ctx c4 :=
      ⟨departs4, .of_rest rest4, fun id sock got =>
        sockets id sock (by simpa only [KernelData.socket?, copied.sockets] using got),
        .of_eq events4⟩
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have went5 : Went T ctx.kernel ctx c5 :=
      went4.still (Reads.yieldChoice asked) (yieldChoice asked).2
    split at ran
    · obtain ⟨_, c6, set, tail⟩ := run_bind_ok ran
      cases set
      cases tail
      exact ⟨went5.departs.trans (Departs.uncurrent _), went5.side.trans ⟨rfl, rfl, rfl⟩,
        fun id sock got => went5.sockets id sock got, went5.emits.trans (.of_eq rfl)⟩
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have went6 : Went T ctx.kernel ctx c6 :=
        went5.still (Reads.lastHolder _ _ read) (lastHolderChoice _ _ read).2
      have others : ∀ x ∈ c5.kernel.tasks.toList,
          (x.fst != tid && members.any fun m => m.fst == x.fst) = false := by
        intro x _
        by_cases self : x.fst = tid
        · simp [self]
        · have none : (members.any fun m => m.fst == x.fst) = false := by
            apply List.any_eq_false.mpr
            rintro ⟨a, t⟩ mem
            rw [memEq] at mem
            unfold KernelData.threadsInOrder at mem
            obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
            have was : ctx.kernel.task? a = some t := by
              simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
                Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
            have same : t.process = task.process := by simpa using grouped
            rcases lone.alone a t was with mine | isInit
            · subst mine
              simp only [beq_iff_eq]
              exact fun eq => self eq.symm
            · obtain ⟨init, initFound, _, _, apart⟩ := lone.init
              subst isInit
              obtain rfl : init = t := Option.some.inj (initFound.symm.trans was)
              exact (apart same).elim
          simp [none]
      have finish : ∀ {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome}, Went T ctx.kernel ctx c →
          (∀ x r, (x.fst != tid && members.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit)) →
          (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l) →
          Went T ctx.kernel ctx l := by
        intro clear f c l o went idle body
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        have arrived := stages_went lone fit went staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine loop_ctx (I := Went T ctx.kernel ctx) _ _ (fun x mem c l v inv step => ?_) arrived
          looped
        rw [idle x ⟨⟩ (others x mem)] at step
        cases step
        exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish went6 (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

end GroupWalk

open GroupWalk in
/-- `exit_group` 231 of a child: no socket output, and the NSM log kept. -/
theorem exitGroupPiece : Pid1HoldsSockets → ChildCallQuiet 231 := by
  intro held h s w tid answers r call inv mi child gateClass selected pending number ran
  obtain ⟨init, initFound, fit⟩ := fit_at held inv mi child selected
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  have lone := KernelFrame.loneChild mi found child
  rw [number] at ran
  have which : catalog.lookup 231 = some (fun raw =>
      growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) := rfl
  refine execute_quiet (T := init.fileTable) which fit.clean (fun {_ mid} body => ?_) ran
  have departs : Departs s.external mid.kernel :=
    Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun _ g => Departs s.external g)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
      (fun held stage => (lone.exitGroup held.1 held.2 (held.1.current.trans current) stage).1)
      ⟨.refl _, mi.sockets⟩ body
  obtain ⟨side, emits⟩ := growing_side
    (P := fun g => Fit init.fileTable g ∧ Quiet s.external g ∧ OnlyVsockSockets g)
    (fun g id start count permissions kind held =>
      ⟨held.1.same (Calm.grow_frame (T := init.fileTable) g id start count permissions kind).1
          (Calm.grow_frame (T := init.fileTable) g id start count permissions kind).2,
        held.2.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
    (fun held stage =>
      let went := group_went (lone_quiet lone held.2.1) held.1 rfl held.2.2
        (held.2.1.current.trans current) stage
      ⟨went.side, went.emits⟩)
    ⟨fit, .refl _, mi.sockets⟩ body
  exact ⟨side.keeps departs, emits⟩

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
