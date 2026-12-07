import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExit
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExitGroup
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentWalk
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.LinuxLemmas.Futex
import ProvableZdr.Gate.LinuxLemmas.ExecveTrace

/-! # `exit_group` (231) keeps the child's kill fields and reports no SIGKILL death of a live child

`Exit.group` by the lone child: the commit stages a group exit with the caller's `.exited` status
(`ResumeKillStep.staged`); unless the reply yields, the caller's exit stages run in place, each one
by `advance_kill` (kernel) and `advance_ev` (events). Only the notify stage reports an exit, with
the group's committed status or the stage's own; a SIGKILL one of these would make the child dying
(`dyingK`) at the stage's kernel, and `ResumeKillStep` carries dying back to the source, where the
live child is not dying. The cleanup stage keeps the events; the release stage appends socket
outputs only (`release_departed_noExit`, the loops of `KernelData.releaseDeparted` with
`releases_noExit`). Copy of the walks of `SigExitGroup` (`lone_runStages_sig`, `lone_group_sig`,
`handler_231_sig`, `exit_group_sig`) with these two relations. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

namespace RcExitGroup

/-- No exit of the child's group in `es` reports a SIGKILL death. -/
def KillFree (tid : Tid) (es : List Event) : Prop :=
  ∀ st, Event.exit tid.toProcessId st ∈ es → killedSig st = false

theorem KillFree.nil (tid : Tid) : KillFree tid [] := by intro _ h; simp at h

theorem KillFree.noExits {tid : Tid} {xs ys : List Event} (a : KillFree tid xs) (b : NoExits ys) :
    KillFree tid (xs ++ ys) := by
  intro st mem
  rcases List.mem_append.mp mem with h | h
  · exact a st h
  · exact absurd h (b _ st)

local macro "unfold_priv " mod:ident name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes name.getId.eraseMacroScopes)))

/-! ## The cleanup stage keeps the events -/

local macro "ev_step" : tactic => `(tactic| first
  | apply keepPure
  | apply keepThrow
  | apply keepGet
  | apply keepAnswer
  | (apply keepModify; intro; rfl)
  | (refine keepBind ?_ (fun _ => ?_))
  | (dsimp only)
  | split)

private theorem keepSetKernel (k : KernelData) : KeepsEvents (setKernel k) := by
  unfold setKernel; apply keepModify; intro; rfl

private theorem keepModifyKernel (f : KernelData → KernelData) : KeepsEvents (modifyKernel f) := by
  unfold modifyKernel
  exact keepBind keepGet (fun _ => keepSetKernel _)

private theorem keepTask : KeepsEvents getCurrentTask := by
  intro ctx v last ran
  obtain ⟨rfl, _⟩ := run_getCurrentTask ran
  rfl

private theorem keepReadBytes (a : BitVec 64) (n : Nat) : KeepsEvents (readUserBytes a n) := by
  unfold readUserBytes readSucceedsOr
  repeat' first | with_reducible apply keepAccess | with_reducible apply keepSpace | ev_step

private theorem keepRead32 (a : BitVec 64) : KeepsEvents (readUser32 a) := by
  unfold readUser32
  exact keepBind (keepReadBytes _ _) (fun _ => keepPure _)

private theorem keepRead64 (a : BitVec 64) : KeepsEvents (readUser64 a) := by
  unfold readUser64
  exact keepBind (keepReadBytes _ _) (fun _ => keepPure _)

private theorem keepWrite32 (a : BitVec 64) (v : BitVec 32) : KeepsEvents (writeUser32 a v) := by
  unfold writeUser32; unfold_writeUserScalar; unfold readSucceedsOr Syscalls.failStore
  repeat' first | with_reducible apply keepAccess | with_reducible apply keepSetKernel | with_reducible apply keepModifyKernel | ev_step

/-- The waiters a wake selects are read from the answers only (`LinuxLemmas.Futex`, lean-x86). -/
private theorem keepWaiterChoice (eligible : List Tid) (count : Nat) :
    KeepsEvents (Futex.WaiterChoice.read eligible count) :=
  fun ran => LinuxLemmas.Futex.waiterChoice_events ran

private theorem keepWake (key : FutexKey) (count : Nat) (bits : BitVec 32) :
    KeepsEvents (Futex.wake key count bits) := by
  unfold Futex.wake
  repeat' first
    | with_reducible exact keepWaiterChoice _ _
    | with_reducible apply keepModifyKernel
    | ev_step

private theorem keepKernelWake : KeepsEvents Futex.KernelWakeChoice.read :=
  fun ran => LinuxLemmas.Futex.kernelWakeChoice_events ran

private theorem keepWakeAt (a : BitVec 64) : KeepsEvents (Futex.wakeAt a) := by
  unfold Futex.wakeAt
  repeat' first
    | with_reducible exact keepWake _ _ _
    | with_reducible exact keepWaiterChoice _ _
    | with_reducible apply keepModifyKernel
    | with_reducible apply keepKernelWake
    | with_reducible apply keepTask
    | with_reducible apply keepSetKernel
    | (unfold_priv LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking; repeat' ev_step)
    | ev_step

private theorem keepDeath (caller : Tid) (a : BitVec 64) (pi pending : Bool) :
    KeepsEvents ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath) caller a pi pending) := by
  unfold_priv LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath
  repeat' first
    | with_reducible apply keepWakeAt
    | with_reducible apply keepRead32
    | with_reducible apply keepWrite32
    | ev_step

private theorem keepWalk (caller : Tid) (head offset pending : BitVec 64) (fuel : Nat) (tagged : BitVec 64) :
    KeepsEvents ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk)
      caller head offset pending fuel tagged) := by
  induction fuel generalizing tagged with
  | zero =>
    unfold_priv LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk
    exact keepPure _
  | succ fuel ih =>
    unfold_priv LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk
    repeat' first
      | with_reducible apply ih
      | with_reducible apply keepRead64
      | with_reducible apply keepDeath
      | ev_step

theorem keepCleanup (tid : Tid) (task : Task) (shared : Bool) : KeepsEvents (Exit.cleanup tid task shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible apply keepWalk
    | with_reducible apply keepDeath
    | with_reducible apply keepRead64
    | with_reducible apply keepWrite32
    | with_reducible apply keepWakeAt
    | ev_step

/-! ## The release stage appends no exit -/

/-- Release outputs are vsock closes (`KernelData.mem_releaseOutputs`, lean-x86): none is
an exit. -/
theorem release_outputs_noExit (before after : KernelData) :
    NoExits (KernelData.releaseOutputs before after) := by
  intro pid st mem
  obtain ⟨id, eq, -⟩ := KernelData.mem_releaseOutputs mem
  cases eq

/-- The events a result carries: none for a kernel, the list for a kernel-and-events pair. -/
class HasEvs (α : Type) where
  evs : α → List Event

instance : HasEvs KernelData := ⟨fun _ => []⟩
instance : HasEvs (KernelData × List Event) := ⟨Prod.snd⟩
instance : HasEvs (List Event × KernelData) := ⟨Prod.fst⟩
instance {α : Type} [HasEvs α] : HasEvs (ForInStep α) :=
  ⟨fun x => match x with | .done a | .yield a => HasEvs.evs a⟩

/-! ## One exit stage -/

private theorem keepCheck (k : KernelData) (pid : ProcessId) :
    KeepsEvents ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) k pid) := by
  rw [Files.check_init_exit_eq]
  unfold liftRequire
  split <;> ev_step

private theorem liftM_ctx {α : Type} {x : Except String α} {ctx last : Context} {v : α}
    (ran : (liftM (Except.mapError Stop.gap x) : SysM α).run ctx = .ok (v, last)) : last = ctx := by
  cases x with
  | error err => cases ran
  | ok a => cases ran; rfl

/-- `finishProcess` reports at most one exit, with the status it publishes. -/
theorem finish_events {s u : KernelData} {pid : ProcessId} {st nst : ExitStatus} {es : List Event}
    (ran : s.finishProcess pid st nst = .ok (u, es)) : ∀ q x, Event.exit q x ∈ es → x = st := by
  unfold KernelData.finishProcess at ran
  dsimp only [Bind.bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran; intro q x h; simp at h; try exact h.2)
    | split at ran

private theorem cleanup_ev {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    last.events = ctx.events := by
  unfold Exit.advance at raw
  obtain ⟨caller, _, getId, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, idEq⟩ := run_getCurrent getId
  obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
  obtain ⟨t, _, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, row⟩ := run_getCurrentTask getTask
  obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some, owner,
    Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  cases store : work.childTidStore with
  | some address =>
    rw [store] at raw
    obtain ⟨_, mid, copied, raw⟩ := run_bind_ok raw
    have same := keepWrite32 _ _ copied
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    exact same
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      rfl
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      have same := keepCleanup _ _ _ cleaned
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact same

private theorem release_ev {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .release) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    ∃ more, last.events = ctx.events ++ more ∧ NoExits more := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error reason => rw [released] at raw; contradiction
  | ok next =>
    -- lean-x86: the release installs `next` with `setReleased`, emitting `releaseOutputs`.
    rw [released] at raw
    dsimp only at raw
    rw [Syscalls.setReleased_run] at raw
    first
      | cases raw
      | (simp only [Except.map] at raw; cases raw)
    exact ⟨KernelData.releaseOutputs k next, rfl, release_outputs_noExit _ _⟩

private theorem notify_ev {ctx last : Context} {out : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (lead : task.process = tid.toProcessId)
    (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some tid)
    (calm : dyingK tid ctx.kernel = false)
    (stage : work.stage = .notify) (ran : (Exit.advance work clear).run ctx = .ok (out, last))
    (old : KillFree tid ctx.events) : KillFree tid last.events := by
  have own := own_origin found phase
  unfold Exit.advance at ran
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
    simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  rw [stage] at ran
  dsimp only at ran
  have retire : ResumeKillStep tid ctx.kernel (VM.retireExitTask ctx.kernel tid task.process) :=
    retire_kill ctx.kernel task.process
  obtain ⟨_, back⟩ := retire_sig (owner := tid) ctx.kernel tid task.process
  have childless : (VM.retireExitTask ctx.kernel tid task.process).childrenOf tid = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨pid, g⟩ member
    letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
    have hit : (VM.retireExitTask ctx.kernel tid task.process).process? pid = some g :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    obtain ⟨g0, was, same⟩ := back pid g hit
    have outside := parents pid g0 was
    rw [← same] at outside
    simp [outside]
  obtain ⟨kernel, c3, reparented, rest⟩ := run_bind_ok ran
  have plain := reparent_run (VM.retireExitTask ctx.kernel tid task.process) tid task ctx group
    childless
  obtain ⟨eq3, eq4⟩ : kernel = VM.retireExitTask ctx.kernel tid task.process ∧ c3 = ctx := by
    have both := reparented.symm.trans plain
    injection both with both
    injection both with first second
    exact ⟨first, second⟩
  rw [eq3, eq4] at rest
  clear eq3 eq4 reparented plain
  split at rest
  · obtain ⟨_, c4, set, tail⟩ := run_bind_ok rest
    cases set
    cases tail
    exact old
  · obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
    have same4 := keepCheck _ _ checked
    split at more
    · rename_i grp hgrp
      obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
      obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
      cases set
      cases tail
      obtain ⟨final, events⟩ := pair
      have done := run_liftM_gap finished
      have same5 := liftM_ctx finished
      subst same5
      have quiet : killedSig (grp.groupExit.getD work.status) = false := by
        cases kill : killedSig (grp.groupExit.getD work.status)
        · rfl
        · exfalso
          have dying : dyingK tid ctx.kernel = true := by
            cases g : grp.groupExit with
            | none =>
              simp only [g, Option.getD_none] at kill
              exact own kill
            | some st =>
              simp only [g, Option.getD_some] at kill
              apply retire.dying
              unfold dyingK
              rw [← lead, hgrp]
              simp [g, kill]
          rw [calm] at dying
          cases dying
      intro st mem
      rcases List.mem_append.mp mem with prior | emitted
      · exact old st (same4 ▸ prior)
      · rw [finish_events done _ st emitted]
        exact quiet
    · first
        | cases more
        | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-- The de-threading yield only reads the answers (lean-x86, `Exit.YieldChoice.read`). -/
theorem keepYield : KeepsEvents Exit.YieldChoice.read :=
  fun ran => congrArg Prod.snd (LinuxLemmas.Execve.Trace.Calm.yieldChoice ran)

/-- The last holder is read from the answers only (lean-x86). -/
theorem keepLastHolder (externalUser : Bool) (holders : List Tid) :
    KeepsEvents (Exit.LastHolderChoice.read externalUser holders) := by
  unfold Exit.LastHolderChoice.read
  repeat' ev_step

/-- One exit stage of the selected child, for the events. -/
theorem advance_ev {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool} {out : Outcome}
    {t : Tid} {task : Task}
    (current : ctx.kernel.current = some t) (found : ctx.kernel.task? t = some task)
    (phase : task.phase = .exiting work) (lead : task.process = t.toProcessId)
    (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some t)
    (calm : dyingK t ctx.kernel = false)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) (old : KillFree t ctx.events) :
    KillFree t last.events := by
  cases st : work.stage with
  | cleanup => exact (cleanup_ev current found st ran) ▸ old
  | release =>
    obtain ⟨more, eq, quiet⟩ := release_ev current found st ran
    rw [eq]; exact old.noExits quiet
  | notify => exact notify_ev current found phase lead group parents calm st ran old

end RcExitGroup

open RcExitGroup

/-! ## The stages, the group exit, the handler -/

/-- A live child is not dying. -/
theorem calm_of_alive {tid : Tid} {k : KernelData} (alive : aliveK tid k = true) : dyingK tid k = false := by
  unfold aliveK at alive
  unfold dyingK
  cases ht : k.task? tid with
  | none => simp [ht] at alive
  | some t =>
    cases hp : k.process? tid.toProcessId with
    | none => simp [ht, hp] at alive
    | some p =>
      simp only [ht, hp, Option.any_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at alive
      obtain ⟨work, ⟨group, status⟩, _⟩ := alive
      simp [work, group, status]

/-- `forIn` over a context invariant (a copy of `loop_kept` with `I` on contexts). -/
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

/-- Stack-growth retries over a kernel invariant and an events invariant (a copy of `retry_exit` with
the conclusion on the last context). -/
private theorem retry_ctx {α : Type} {P : KernelData → Prop} {E : List Event → Prop}
    {Q : KernelData → List Event → Prop}
    {body : SysM α}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last v}, P ctx.kernel → E ctx.events → body.run ctx = .ok (v, last) →
      Q last.kernel last.events)
    {ctx last : Context} {v : α} (holds : P ctx.kernel) (old : E ctx.events)
    (ran : (growingStacks body).run ctx = .ok (v, last)) : Q last.kernel last.events := by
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

/-- The lone child's stages: the kill fields, and while the child was not dying at the start, no
SIGKILL report of its group. -/
theorem lone_runStages_rk {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (lead0 : task.process = tid.toProcessId)
    {stages : List Task.ExitStage} {clear : Option Bool} {ctx last : Context} {v : Unit}
    (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (old : KillFree tid ctx.events)
    (ran : (Exit.runStages tid stages clear).run ctx = .ok (v, last)) :
    ResumeKillStep tid ctx.kernel last.kernel ∧ Departs s last.kernel ∧ OnlyVsockSockets last.kernel ∧
      (dyingK tid ctx.kernel = false → KillFree tid last.events) := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, mid, looped, tail⟩ := run_bind_ok ran
  cases tail
  refine loop_ctx (I := fun g => ResumeKillStep tid ctx.kernel g.kernel ∧ Departs s g.kernel ∧
      OnlyVsockSockets g.kernel ∧ (dyingK tid ctx.kernel = false → KillFree tid g.events)) _ _
    (fun due _ c l v inv body => ?_) ⟨.refl _ _, departs, sockets, fun _ => old⟩ looped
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
      have step := advance_kill (ctx := { c with kernel := { c.kernel with current := some tid } })
        (fun id sock g => inv.2.2.1 id sock g) rfl got exiting lead grp parents advanced
      have mid : ResumeKillStep tid ctx.kernel ({ c.kernel with current := some tid } : KernelData) :=
        inv.1.trans (.tables rfl rfl)
      refine ⟨mid.trans step, reached, socks, fun calm0 => ?_⟩
      have calmC : dyingK tid c.kernel = false := by
        cases h : dyingK tid c.kernel
        · rfl
        · have back := inv.1.dying h
          rw [calm0] at back
          cases back
      exact advance_ev (ctx := { c with kernel := { c.kernel with current := some tid } })
        rfl got exiting lead grp parents calmC advanced (inv.2.2.2 calm0)
    · cases body; exact inv
  · cases body; exact inv

/-- Committing the group exit with a status that is not a SIGKILL death. -/
private theorem commit_rk {tid : Tid} {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)} (notKill : killedSig status = false)
    (lead : ∀ t, ctx.kernel.task? tid = some t → t.process = tid.toProcessId)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run
      ctx = .ok (members, last)) :
    ResumeKillStep tid ctx.kernel last.kernel ∧ last.events = ctx.events := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    exact ⟨(ResumeKillStep.staged chosen notKill lead).trans (.tables rfl rfl), rfl⟩

/-- `Exit.group` by the lone child `tid`, from a kernel with the base's tables. -/
theorem lone_group_rk {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (lead0 : task.process = tid.toProcessId)
    {status : BitVec 32} {ctx last : Context} {out : Outcome}
    (start : Quiet s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (old : KillFree tid ctx.events)
    (ran : (Exit.group status).run ctx = .ok (out, last)) :
    ResumeKillStep tid ctx.kernel last.kernel ∧ (dyingK tid ctx.kernel = false → KillFree tid last.events) := by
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
    obtain ⟨commitKill, events4⟩ := commit_rk (tid := tid) (by rfl)
      (fun t hit => by rw [lookup, lone.found] at hit; cases hit; exact lead0) committed
    have copied := (Files.commit_group_frame committed).2
    have socks4 : OnlyVsockSockets c4.kernel := fun id sock got =>
      sockets id sock (by simpa only [KernelData.socket?, copied.sockets] using got)
    have reached4 : Departs s c4.kernel := (Departs.of_quiet start).trans departs
    have calm4 : dyingK tid ctx.kernel = false → dyingK tid c4.kernel = false := by
      intro calm
      cases h : dyingK tid c4.kernel
      · rfl
      · have back := commitKill.dying h
        rw [calm] at back
        cases back
    have old4 : KillFree tid c4.events := by rw [events4]; exact old
    -- the rest of the body, from the committed kernel `c4`
    suffices rest : ResumeKillStep tid c4.kernel last.kernel ∧
        (dyingK tid c4.kernel = false → KillFree tid last.events) from
      ⟨commitKill.trans rest.1, fun calm => rest.2 (calm4 calm)⟩
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    have ev5 : c5.events = c4.events := keepYield asked
    split at ran
    · obtain ⟨_, c6, set, tail⟩ := run_bind_ok ran
      cases set
      cases tail
      refine ⟨by rw [← same5]; exact .tables rfl rfl, fun _ => ?_⟩
      change KillFree tid c5.events
      rw [ev5]; exact old4
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have reached6 : Departs s c6.kernel := by rw [same6, same5]; exact reached4
      have socks6 : OnlyVsockSockets c6.kernel := by rw [same6, same5]; exact socks4
      have old6 : KillFree tid c6.events := by
        rw [keepLastHolder _ _ read, ev5]; exact old4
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
          KillFree tid c.events →
          (∀ x r, (x.fst != tid && members.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit)) →
          (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l) →
          ResumeKillStep tid c4.kernel l.kernel ∧ (dyingK tid c4.kernel = false → KillFree tid l.events) := by
        intro clear f c l o reached socks same evs idle body
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨arrived, _, _, evs7⟩ := lone_runStages_rk lone lead0 reached socks evs staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        rw [← same]
        refine loop_ctx (I := fun g => ResumeKillStep tid c.kernel g.kernel ∧
            (dyingK tid c.kernel = false → KillFree tid g.events)) _ _
          (fun x mem c l v inv step => ?_) ⟨arrived, evs7⟩ looped
        rw [idle x ⟨⟩ (others x mem)] at step
        cases step
        exact inv
      have same64 : c6.kernel = c4.kernel := by rw [same6, same5]
      -- lean-x86: the last holder is read as a `LastHolderChoice` (its admission check
      -- is part of the read), so the stages run with no further split.
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish reached6 socks6 same64 old6
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

/-- `exit_group` (231) by the lone child `owner`. -/
theorem handler_231_rk {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r} {task : Task}
    (selected : k.current = some owner) (lone : Lone k owner task) (lead0 : task.process = owner.toProcessId)
    (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) :
    ResumeKillStep owner k r.kernel ∧ NoKillExit owner k r.events := by
  have body : ∀ {last out}, (growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))).run
      {kernel := k, answers, cpu} = .ok (out, last) →
      ResumeKillStep owner k last.kernel ∧ (dyingK owner k = false → KillFree owner last.events) :=
    fun run => retry_ctx (P := fun g => Quiet k g ∧ OnlyVsockSockets g)
      (E := KillFree owner)
      (Q := fun g es => ResumeKillStep owner k g ∧ (dyingK owner k = false → KillFree owner es))
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock ((privconst% ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
            ProvableZdr.Gate.Proof.ChildCases.grow_socket) g id start count permissions kind sid ▸ got)⟩)
      (fun {c l v} held evs stage => by
        have frame : ResumeKillStep owner k c.kernel := .tables held.1.tasks held.1.processes
        have forth : dyingK owner k = false → dyingK owner c.kernel = false := by
          intro calm
          cases h : dyingK owner c.kernel
          · rfl
          · have := frame.dying h
            rw [calm] at this
            cases this
        obtain ⟨kill, ev⟩ := lone_group_rk lone lead0 held.1 held.2 (held.1.current.trans selected)
          evs stage
        exact ⟨frame.trans kill, fun calm => ev (forth calm)⟩)
      ⟨.refl _, sockets⟩ (KillFree.nil owner) run
  refine ⟨Rk.dispatch (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32)))
    (ResumeKillStep.refl _ _) rfl (fun run => (body run).1) ran, fun alive => ?_⟩
  obtain ⟨last, run, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events
    (body := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ran
  rw [events]
  exact (body run).2 (calm_of_alive alive)

/-- `exit_group` (231) at a reached reply: PID 1 never issues it, so the caller is the lone child
(`ChildCases.loneChild`), the domain's child `tid`, which leads its group. -/
theorem exit_group_rk {h s w answers t r} {tid : Tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (facts : Procs.Facts s.external (some tid))
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ResumeKillStep tid s.external r.kernel ∧ NoKillExit tid s.external r.events := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain rfl : t = tid := by
    rcases facts.domain.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Option.isSome_of_eq_some found)) with one | other
    · exact absurd one child
    · exact Option.some.inj other
  rw [number] at ran
  exact handler_231_rk current (ChildCases.loneChild inv mi found child) (facts.leaders t _ found)
    mi.sockets ran

end ProvableZdr.Gate.Proof.KfSigkill
