import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitCopies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExitGroup
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvHandlers
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.JointExitEvents
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk KfSigkill Procs Procs.ExitGroupCall

private theorem stage {ctx last : Context} {tid task work clear out child} (s : Active child ctx.kernel)
    (sel : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (off : tid ≠ pid1) (clean : NoExits ctx.events)
    (raw : (Exit.advance work clear).run ctx = .ok (out,last)) :
    (Active child {last.kernel with current := none} ∧ NoExits last.events) ∨ last.kernel.task? tid = none := by
  cases h : work.stage with
  | notify => exact .inr (Procs.exit_notify_body s.handler.facts s.init s.quiet s.handler.ready.actions
      s.handler.empty off sel row h raw).2.2
  | cleanup =>
    cases s.stage sel row phase off raw with
    | removed _ gone => exact .inr gone
    | active act => exact .inl ⟨act,Src.Copies.RcExitGroup.cleanup_ev sel row h raw ▸ clean⟩
  | release =>
    obtain ⟨more,eq,free⟩ := Src.Copies.RcExitGroup.release_ev sel row h raw
    cases s.stage sel row phase off raw with
    | removed _ gone => exact .inr gone
    | active act => exact .inl ⟨act,eq ▸ clean.append free⟩

private theorem stages {ctx last : Context} {tid child due clear v}
    (start : (Active child {ctx.kernel with current := none} ∧ NoExits ctx.events) ∨ ctx.kernel.task? tid = none)
    (off : tid ≠ pid1) (ran : (Exit.runStages tid due clear).run ctx = .ok (v,last)) :
    (Active child {last.kernel with current := none} ∧ NoExits last.events) ∨ last.kernel.task? tid = none := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, _, looped, tail⟩ := run_bind_ok ran
  cases tail
  apply Src.Copies.ExitPub.loop_ctx
    (I := fun c => (Active child {c.kernel with current := none} ∧ NoExits c.events) ∨ c.kernel.task? tid = none)
    _ _ _ start looped
  intro due _ c l v inv body
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work workAt
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      cases hit : c.kernel.task? tid with
      | none => rw [hit] at workAt; cases workAt
      | some t =>
        have phase : t.phase = .exiting work := by
          rw [hit] at workAt
          change t.exitWork = some work at workAt
          unfold Task.exitWork at workAt
          split at workAt <;> cases workAt
          assumption
        rcases inv with ⟨s,clean⟩ | gone
        · have f := s.handler.facts.select (t := tid) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          let selected := s.selection (some tid) f
          exact stage (ctx := {c with kernel := {c.kernel with current := some tid}}) selected rfl hit phase off clean advanced
        · exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
    · cases body; exact inv
  · cases body; exact inv

private theorem group {ctx last : Context} {tid task status out child}
    (h : Active child ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) (ran : (Exit.group status).run ctx = .ok (out,last)) :
    NoExits ctx.events → NoExits last.events ∨ last.kernel.task? tid = none := by
  intro clean
  unfold Exit.group at ran
  obtain ⟨caller, c1, getId, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent getId
  rw [eq1] at ran
  clear eq1 c1 getId
  obtain rfl : tid = caller := Option.some.inj (cur.symm.trans selected)
  obtain ⟨running, c2, getTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, hit⟩ := run_getCurrentTask getTask
  rw [eq2] at ran
  clear eq2 c2 getTask
  obtain rfl : task = running := by simpa [KernelData.currentTask?, cur, row] using hit
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok permitted =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨ids, c4, committed, ran⟩ := run_bind_ok ran
    have solo := (Files.commit_group_frame committed).1.trans (members h.handler.facts.leaders row)
    have after := commit h row off committed
    have e4 := (Src.Copies.commit_rk
      (tid := tid) (by rfl) (h.handler.facts.leaders tid) committed).2
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    have e5 := RcExitGroup.keepYield asked
    split at ran
    · obtain ⟨_, _, set, finish⟩ := run_bind_ok ran
      cases set; cases finish
      exact .inl ((e5.trans e4) ▸ clean)
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : Active child {c.kernel with current := none})
          (ec : NoExits c.events)
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit))
          (body : (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l)) :
          NoExits l.events ∨ l.kernel.task? tid = none := by
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        have arrived := stages (.inl ⟨prior,ec⟩) off staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        apply Src.Copies.ExitPub.loop_ctx
          (I := fun c => NoExits c.events ∨ c.kernel.task? tid = none) _ _ _ (arrived.imp_left And.right) looped
        intro x _ c l v inv step
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact inv
      -- lean-x86: the last holder is read as a `LastHolderChoice` (its admission check
      -- is part of the read), so the stages run with no further split.
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ after) ((RcExitGroup.keepLastHolder _ _ read).trans (e5.trans e4) ▸ clean)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran


private theorem rawGroup {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 231)
    (off : tid ≠ pid1) (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.outcome = .exits ∧ (NoExits r.events ∨ r.kernel.task? tid = none) := by
  obtain ⟨child,facts⟩ := mi.procs
  have exits := (Procs.ExitGroupCall.dispatchResult mi facts call number ran).1
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  rw [number] at ran
  obtain ⟨last,run,same⟩ := Src.Copies.ExitPub.dispatch_exits
    (body := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ran
  obtain ⟨kernel,events⟩ := same exits
  refine ⟨exits,?_⟩
  rw [kernel,events]
  apply Src.Copies.ExitPub.retry_ctx
    (P := fun k => Active child k ∧ k.current = some tid ∧ k.task? tid = some call.task)
    (Q := fun _ k es => NoExits es ∨ k.task? tid = none) _ _ ⟨.of_machine mi facts,cur,row⟩ rfl run
  · intro k id addr n perm kind h
    exact ⟨h.1.grow ..,by unfold StackGrowth.grow; split <;> exact h.2⟩
  · intro c l v h empty raw
    exact group h.1 h.2.1 h.2.2 off raw (empty ▸ NoExits.nil)

private theorem rawStage {s : KernelState} {tid task work answers r} (mi : MachineInv s)
    (cur : s.external.current = some tid) (row : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (off : tid ≠ pid1)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    r.outcome = .exits ∧ (NoExits r.events ∨ r.kernel.task? tid = none) := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨last,body,kEq,eEq⟩ := Src.Copies.ExitPub.runOutcome_events ran
  refine ⟨Src.Copies.ExitPub.stage_exits ran,?_⟩
  rw [kEq,eEq]
  unfold Syscalls.advanceExit at body
  apply Src.Copies.ExitPub.retry_ctx
    (P := fun k => Active child k ∧ k.current = some tid ∧ k.task? tid = some task)
    (Q := fun _ k es => NoExits es ∨ k.task? tid = none) _ _ ⟨.of_machine mi facts,cur,row⟩ rfl body
  · intro k id addr n perm kind h
    exact ⟨h.1.grow ..,by unfold StackGrowth.grow; split <;> exact h.2⟩
  · intro c l v h empty raw
    exact (stage h.1 h.2.1 h.2.2 phase off (empty ▸ NoExits.nil) raw).imp_left And.right

theorem reply {h s w tid answers u es task} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : s.external.current = some tid) (off : tid ≠ pid1) (present : u.external.task? tid = some task)
    (step : Engine.step P s (.reply answers) = .next u es) : NoExits es := by
  have mi := src.machine
  have finish {r : Syscalls.Result} (done_ : Engine.completeSyscall P s tid r = .next u es)
      (raw : r.outcome = .exits ∧ (NoExits r.events ∨ r.kernel.task? tid = none)) : NoExits es := by
    obtain ⟨k,e,_⟩ := completeSyscall_exits raw.1 done_
    exact e ▸ raw.2.resolve_right (fun gone => Option.some_ne_none _ (present.symm.trans (k ▸ gone)))
  cases KernelFrame.reply mi step with
  | start _ row phase => exact (src.extra.prefixRest.noStarting _ _ _ _ row phase).elim
  | exit _ cur row phase ran done_ =>
    cases Option.some.inj (sel.symm.trans cur)
    exact finish done_ (rawStage mi sel row phase off ran)
  | syscall call r pending ran done_ allowed kept ready noRestore =>
    obtain ⟨cur,_,_⟩ := pendingSyscall_lookup call
    cases Option.some.inj (sel.symm.trans cur)
    by_cases nr : (Engine.syscallNumber call.entry.context).toNat = 231
    · exact finish done_ (rawGroup mi call (BitVec.eq_of_toNat_eq nr) off ran)
    · exact completionEvents ready noRestore done_ ▸ handlerExitFree call inv mi pending nr ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.JointExitEvents
