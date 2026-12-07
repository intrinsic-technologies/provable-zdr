import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillDeliver
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExec

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs
open Contracts.Reply.HandlerEvents

/-! ## The loader death -/

/-- Copy of the parent's `fatal_events` (`EvSignal.lean`), keeping the result: `Exit.fatal` of a group
other than PID 1's, from a kernel with `Files.DeliveryReady`, stages the group's exit and ends in
`.exits`. -/
theorem fatal_result {ctx last : Context} {pid : ProcessId} {status : ExitStatus} {value : Outcome}
    (ready : Files.DeliveryReady ctx.kernel) (init : pid ≠ .namespaceInit)
    (ran : (Exit.fatal pid status).run ctx = .ok (value,last)) :
    ∃ p, ctx.kernel.process? pid = some p ∧ value = .exits ∧
      last = {ctx with kernel := (VM.startGroupExitMembers ctx.kernel pid p status
        (ctx.kernel.threadsInOrder pid))} := by
  have ok : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  cases grp : ctx.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, grp] at ran
    contradiction
  | some p =>
    obtain ⟨t,present,identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads present (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status grp (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact ⟨p, rfl, rfl, rfl⟩

/-- The child's loader death: its event, then its group's SIGSEGV exit, ending in `.exits`. -/
theorem loader_fatal_run {ctx last : Context} {file : FileId} {out : Outcome} {tid : Tid} {cur : Task}
    (ready : Files.DeliveryReady ctx.kernel) (child : tid ≠ pid1)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some cur)
    (own : cur.process = tid.toProcessId)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) :
    ∃ p, ctx.kernel.process? tid.toProcessId = some p ∧ out = .exits ∧
      last.events = ctx.events ++ [.execLoaderDeath tid.toProcessId file] ∧
      last.kernel = VM.startGroupExitMembers ctx.kernel tid.toProcessId p (.killed Signal.SIGSEGV true)
        (ctx.kernel.threadsInOrder tid.toProcessId) := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨running, c1, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, isCurrent⟩ := run_getCurrentTask gotTask
  rw [eq1] at ran
  obtain rfl : cur = running := by
    simpa [KernelData.currentTask?, current, found] using isCurrent
  rw [own] at ran
  obtain ⟨_, c2, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, c3, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  have ne : tid.toProcessId ≠ .namespaceInit := toProcessId_ne child
  have same : ctx.kernel.clearUnkillable tid.toProcessId = ctx.kernel := by
    unfold KernelData.clearUnkillable
    simp [ne]
  have ready3 : Files.DeliveryReady (ctx.kernel.clearUnkillable tid.toProcessId) := by
    rw [same]; exact ready
  obtain ⟨p, hp, hv, hl⟩ := fatal_result (ran := ran) ready3 ne
  refine ⟨p, ?_, hv, ?_, ?_⟩
  · rw [← same]; exact hp
  · subst hl; rfl
  · subst hl
    show VM.startGroupExitMembers (ctx.kernel.clearUnkillable tid.toProcessId) _ _ _
      ((ctx.kernel.clearUnkillable tid.toProcessId).threadsInOrder _) = _
    rw [same]

end ProvableZdr.Gate.Proof.KfSigkill
