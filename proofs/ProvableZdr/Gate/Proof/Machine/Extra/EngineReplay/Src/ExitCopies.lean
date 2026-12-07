import ProvableZdr.Gate.TraceProofs.SoloFatal
import ProvableZdr.Gate.Proof.ChildLifetime
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupStage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroup
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExitGroup
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Close

/-! Copied: public copies of the `private` theorems the joint exit chain uses, each with its source's
statement, proof and `open` lines, so no module of the chain names a private constant. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.Copies

section SoloFatal
/-! Copy of private theorems in `ProvableZdr.Gate.TraceProofs.SoloFatal`. -/
open LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection
open ProvableZdr.Spec ProvableZdr.Spec.Gate ProvableZdr.Gate.FrameProofs

theorem reparent_fields (k : KernelData) (children : List ProcessId) :
    let adopted := k.reparentChildren children none
    adopted.pipes = k.pipes ∧ adopted.tasks = k.tasks := by
  induction children generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons pid tail ih =>
    exact ih (k.modifyProcess pid fun p => {p with parentThread := none, externalParent := some .unknown})

end SoloFatal

section ChildLifetime
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.ChildLifetime`. -/
open Spec Spec.Gate LinuxUser

theorem childAfter_kept {o : Option Tid} {e : Edge} {t : Tid} (after : childAfter o e = some t)
    (safe : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → n ≤ 0) :
    o = some t := by
  unfold childAfter at after
  cases got : e.call with
  | none => simpa [got] using after
  | some c =>
    rw [got] at after
    by_cases who : c.tid = pid1
    · simp only [who, ne_eq, not_true_eq_false, ite_false] at after
      split at after
      · rename_i n fork result
        have small := safe c n got who fork result
        simpa only [show ¬ (0 < n) by omega, ↓reduceIte] using after
      · split at after
        · split at after
          · cases after
          · exact after
        · cases after
      · exact after
    · simpa [who] using after

end ChildLifetime

section ExitingSinkProof
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof`. -/
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

theorem outstanding_back {t : Tid} : ∀ (ys pre : List Edge),
    outstandingChild (pre ++ ys) = some t →
    (∀ y ∈ ys, ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
    outstandingChild pre = some t := by
  intro ys
  induction ys with
  | nil => intro pre out _; simpa using out
  | cons y ys ih =>
    intro pre out safe
    have next := ih (pre ++ [y]) (by simpa [List.append_assoc] using out)
      (fun z mem => safe z (List.mem_cons_of_mem _ mem))
    rw [outstandingChild_snoc] at next
    exact childAfter_kept next
      (fun c n call who nr res => (safe y List.mem_cons_self c n call who nr res).elim)

end ExitingSinkProof

section ChildExecProjection
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection`. -/
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Proof.Extra.ChildTrack

theorem fork_after_start {base past pre : List Edge} {f : Edge} {tail tid}
    (cut : base ++ past = pre ++ f :: tail) (empty : outstandingChild base = none)
    (live : ∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) :
    ∃ prior, pre = base ++ prior ∧ past = prior ++ f :: tail := by
  rcases List.append_eq_append_iff.mp cut with yes | ⟨xs,baseAt,body⟩
  · exact yes
  · cases xs with
    | nil =>
      simp only [List.nil_append,List.append_nil] at baseAt body
      exact ⟨[],by simp [baseAt],body.symm⟩
    | cons x xs =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj body
      have atCut := live xs.length (by simp)
      change outstandingChild ((pre ++ [f]) ++ (xs ++ past).take xs.length) = some tid at atCut
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,List.append_assoc,
        List.singleton_append,←baseAt,empty] at atCut
      contradiction

end ChildExecProjection

section ParentKillGroupStage
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupStage`. -/
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Procs KfSigkill
open Extra.ExitGroupFrame
open ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit

theorem changeWork {k : KernelData} {tid : Tid} {w : Task.ExitWork}
    (old : ChildExitCommitments k) (code : groupExitOf k tid = some w.status) :
    ChildExitCommitments {k.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  intro q next child hit
  change ((k.modifyTask tid _).task? q).bind Task.exitWork = some next at hit
  change groupExitOf k q = some next.status
  rw [Procs.task?_modifyTask] at hit
  split at hit
  · subst q
    cases h : k.task? tid <;> simp [h,Task.exitWork] at hit
    exact hit ▸ code
  · exact old child hit

end ParentKillGroupStage

section ParentKillGroup
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroup`. -/
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill

theorem replyCatalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [16,41,158,228] ∨ n ∈ [0,1,19,20] ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 231 := by decide

theorem reply {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : ChildExitCommitments s.external) (step : Engine.step P s (.reply answers) = .next u es) :
    ChildExitCommitments u.external := by
  have mi := src.machine
  cases KernelFrame.reply mi step with
  | exit _ cur row phase ran done_ => exact ExitCommit.exitReply mi old cur row phase ran done_
  | start _ row phase => exact (src.extra.prefixRest.noStarting _ _ _ _ row phase).elim
  | @syscall tid call r pending ran done_ allowed _ ready noRestore _ _ fork =>
    by_cases kill : (Engine.syscallNumber call.entry.context).toNat = 62
    · have parent : tid = pid1 := by
        apply Classical.byContradiction
        intro child
        have member := mi.childCalls.pending_number child call
        rw [kill] at member
        exact absurd member (by decide)
      subst tid
      exact ExitCommit.kill inv src old call pending kill step
    refine ExitCommit.complete ?_ (Fields.Pid1.replyHandler inv mi call pending ran).leaders ready noRestore done_
    obtain ⟨_,facts⟩ := mi.procs
    rcases replyCatalog _ allowed with scalar | special | io | clone | exec | dead | group
    · exact old.simple mi.sockets facts scalar ran
    · exact ChildExitCommitments.other mi old call special ran
    · exact ExitCommit.io mi old call io ran
    · exact ExitCommit.fork old (fork (BitVec.eq_of_toNat_eq clone))
    · exact ExitCommit.exec mi call (BitVec.eq_of_toNat_eq exec) ran done_
    · exact (kill dead).elim
    · exact ExitCommit.exitGroup mi old call (BitVec.eq_of_toNat_eq group) ran

end ParentKillGroup

section ExitPublication
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication`. -/
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Frame.Publication
open ProvableZdr.Gate.Proof.KfSigkill ProvableZdr.Gate.Proof.KfSigkill.ExitPub

namespace ExitPub

theorem loop_ctx {α : Type} {I : Context → Prop} (items : List α)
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

theorem retry_ctx {α : Type} {P : KernelData → Prop} {Q : α → KernelData → List Event → Prop}
    {body : SysM α}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last v}, P ctx.kernel → ctx.events = [] → body.run ctx = .ok (v, last) →
      Q v last.kernel last.events)
    {ctx last : Context} {v : α} (holds : P ctx.kernel) (old : ctx.events = [])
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

theorem runOutcome_events {k : KernelData} {answers cpu r} {body : SysM Outcome}
    (done : runOutcome k answers body cpu = .ok r) :
    ∃ last, body.run { kernel := k, answers := answers, cpu := cpu } = .ok (r.outcome, last) ∧
      r.kernel = last.kernel ∧ r.events = last.events := by
  unfold runOutcome at done
  cases eq : body.run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
      (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
    dsimp only at done
    split at done
    · first
        | cases done
        | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
    · cases done; exact ⟨ctx, rfl, rfl, rfl⟩

theorem dispatch_exits {k nr raw answers cpu r body}
    (route : catalog.lookup nr = some body)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    ∃ last, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (r.outcome,last) ∧
      (r.outcome = .exits → r.kernel = last.kernel ∧ r.events = last.events) := by
  unfold Syscalls.execute at ran
  rw [route] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair run
  obtain ⟨out,after⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at run
  obtain ⟨value,mid,handler,finish⟩ := Files.sysm_bind_ok run
  cases value <;> dsimp only at finish <;> try (cases finish; exact ⟨_,handler,fun _ => ⟨rfl, rfl⟩⟩)
  obtain ⟨task,next,getTask,sweep⟩ := Files.sysm_bind_ok finish
  obtain ⟨⟨⟩,last,release,done_⟩ := Files.sysm_bind_ok sweep
  cases done_
  have same : next = mid := by
    unfold getCurrentTask at getTask
    rw [StateT.run_bind,StateT.run_get,pure_bind] at getTask
    split at getTask <;> cases getTask
    rfl
  subst next
  exact ⟨_,handler,fun h => by cases h⟩

theorem stage_exits {k : KernelData} {answers cpu r} {work : Task.ExitWork}
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) : r.outcome = .exits := by
  obtain ⟨last, body, _⟩ := runOutcome_ok ran
  unfold Syscalls.advanceExit at body
  exact retry_exit (P := fun _ => True) (Q := fun v _ => v = .exits) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ run => advance_exits work none run) trivial body

end ExitPub

end ExitPublication

section ReplyCurrentExitGroup
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExitGroup`. -/
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents
open ProvableZdr.Gate.Proof.KfSigkill ProvableZdr.Gate.Proof.KfSigkill.RcExitGroup

local macro "ev_step" : tactic => `(tactic| first
  | apply keepPure
  | apply keepThrow
  | apply keepGet
  | apply keepAnswer
  | (apply keepModify; intro; rfl)
  | (refine keepBind ?_ (fun _ => ?_))
  | (dsimp only)
  | split)

namespace RcExitGroup

theorem keepSetKernel (k : KernelData) : KeepsEvents (setKernel k) := by
  unfold setKernel; apply keepModify; intro; rfl

theorem keepModifyKernel (f : KernelData → KernelData) : KeepsEvents (modifyKernel f) := by
  unfold modifyKernel
  exact keepBind keepGet (fun _ => keepSetKernel _)

theorem keepWrite32 (a : BitVec 64) (v : BitVec 32) : KeepsEvents (writeUser32 a v) := by
  unfold writeUser32; unfold_writeUserScalar; unfold readSucceedsOr Syscalls.failStore
  repeat' first | with_reducible apply keepAccess | with_reducible apply keepSetKernel | with_reducible apply keepModifyKernel | ev_step

theorem cleanup_ev {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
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

theorem release_ev {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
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
    exact ⟨KernelData.releaseOutputs k next, rfl, ProvableZdr.Gate.Proof.KfSigkill.RcExitGroup.release_outputs_noExit _ _⟩

end RcExitGroup

end ReplyCurrentExitGroup

section ReplyCurrentExitGroupCommit
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExitGroup`. -/
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents
open ProvableZdr.Gate.Proof.KfSigkill ProvableZdr.Gate.Proof.KfSigkill.RcExitGroup

local macro "commitGroup%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.commitGroup))

theorem commit_rk {tid : Tid} {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)} (notKill : killedSig status = false)
    (lead : ∀ t, ctx.kernel.task? tid = some t → t.process = tid.toProcessId)
    (ran : (commitGroup% pid status).run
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

end ReplyCurrentExitGroupCommit

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.Copies
