import ProvableZdr.Llama2c.Main.Exit.SiteTrace
import ProvableZdr.Llama2c.Main.Exit.Reply
import ProvableZdr.Llama2c.Main.Exit.CallFrame
import ProvableZdr.Llama2c.CallLegs.Turn

namespace ProvableZdr.Llama2c.Main.Exit

open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs

private theorem progress {x : State Img.image} {tid work} (ag : Agrees Img.instrs.lifting x)
    (staged : ExitStaged x tid work) : Composition.Advance x.machine := by
  have withCurrent {y : State Img.image} (agree : Agrees Img.instrs.lifting y)
      (hy : ExitStaged y tid work) (cur : y.machine.external.current = some tid) :
      ∃ z es, Engine.step P y.machine (.reply []) = .next z es ∧
        (es = [] ∨ ∃ pid status, es = [.exit pid status]) := by
    rcases hy.reply_nil agree cur with ⟨_, _, z, go, _⟩ | ⟨_, task, z, _, go, _⟩
    · exact ⟨_, _, (step_next go).1, .inl rfl⟩
    · exact ⟨_, _, (step_next go).1, .inr ⟨_, _, rfl⟩⟩
  rcases staged.kernel.current with off | cur
  · obtain ⟨y, go, _, kernel, selected⟩ := staged.schedule ag off
    obtain ⟨z, es, next, empty | ⟨_, _, ended⟩⟩ :=
      withCurrent (ag.schedule go) selected (kernel ▸ rfl)
    · subst es
      exact ⟨[.schedule tid, .reply []], .inr ⟨by simp [Ladder.trace, (step_next go).1, next, Ladder.exitStatus?], by change 0 < 1; decide⟩⟩
    · subst es
      exact ⟨[.schedule tid, .reply []], .inl (by simp [Ladder.trace, (step_next go).1, next, Ladder.exitStatus?])⟩
  · obtain ⟨z, es, next, empty | ⟨_, _, ended⟩⟩ := withCurrent ag staged cur
    · subst es
      exact advanceOfProductive next rfl
    · subst es
      exact ⟨[.reply []], .inl (by simp [Ladder.trace, next, Ladder.exitStatus?])⟩

theorem kernelTables {l : Launch} {s : KernelState} {task proc status stage} {x : State Img.image}
    (h : StagedFrom x s.external l.tid task proc status stage) :
    x.machine.external.openFiles = s.external.openFiles ∧ x.machine.external.sockets = s.external.sockets := by
  obtain ⟨entry, hp⟩ := h.pending
  have files := startGroupExit_openFiles s.external l.tid task proc status entry hp h.quiet
  have sockets := startGroupExit_sockets s.external l.tid task proc status hp h.quiet
  rcases h.kernel with eq | eq <;> rw [eq] <;> rcases stage with _ | (_ | _ | _) <;> exact ⟨files, sockets⟩

theorem expiryStage {l : Launch} {s : KernelState} {task proc status stage} {x : State Img.image}
    (h : StagedFrom x s.external l.tid task proc status stage)
    (file timer deadline time) :
    StagedFrom (expiredState x file timer deadline time) (expiredKernel s.external file timer deadline time)
      l.tid task proc status stage := by
  obtain ⟨entry, phase⟩ := h.pending
  let change (k : KernelData) := expiredKernel k file timer deadline time
  have start : startGroupExit (change s.external) l.tid task proc status =
      change (startGroupExit s.external l.tid task proc status) := by
    have quiet (k : KernelData) : k.retargetSignals l.tid task (~~~task.blockedSignals) = k := by
      simp [KernelData.retargetSignals, h.quiet]
    simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil, Syscalls.Exit.beginThread,
      Task.exitWork, phase, quiet, Option.isSome_none, Bool.false_eq_true, ite_false, Task.heldWait, Id.run, pure]
    split <;> split <;> first | rfl | contradiction
  have comm : stagedKernel (change s.external) l.tid task proc status stage =
      change (stagedKernel s.external l.tid task proc status stage) := by
    rcases stage with _ | (_ | _ | _) <;> simp only [stagedKernel, start] <;> rfl
  refine ⟨h.found, h.pending, h.quiet, ?_, h.staged.expired ..⟩
  change change x.machine.external = _ ∨ change x.machine.external = _
  rw [comm]
  rcases h.kernel with eq | eq
  · exact .inl (by rw [eq])
  · exact .inr (by rw [eq]; rfl)

private structure StageAt (l : Launch) (x : State Img.image) (n : Nat) : Prop where
  witness : ∃ (s : KernelState) (task : Task) (proc : LinuxUser.Process) (status : ExitStatus) (stage : ExitStep),
    Spec.Llama2c.Outcome status ∧ Safe l.initial s l.tid l.ports ∧ OnlyTask s l.tid ∧
    (∀ t, s.external.task? l.tid = some t → t.process = l.tid.toProcessId) ∧
    (∀ id, s.external.socket? id = none) ∧ proc.groupExit = none ∧
    StagedFrom x s.external l.tid task proc status stage ∧
    exitStagesLeft (stagedWork proc status stage) ≤ n
  agrees : Agrees Img.instrs.lifting x

def stagedInvariant (l : Launch) : ExpiryInvariant l (fun _ => False) where
  live k n := ∃ x : State Img.image, x.machine = k ∧ StageAt l x n
  facts := by
    rintro _ _ ⟨x,rfl,⟨⟨_,_,_,_,_,_,_,_,_,_,_,stage,_⟩,_⟩⟩ _
    obtain ⟨_,found,phase,_⟩ := stage.staged.kernel.task
    exact StateFacts.of_not_user (by rw [found]; simp [phase])
      (PendingReadOpen.of_not_syscall found (by simp [phase]))
      (PendingCallAllowed.of_not_syscall found (by simp [phase]))
  turn := by
    rintro _ n ⟨x, rfl, ⟨⟨s, task, proc, status, stage, allowed, safe, only, owner, noSocket, fresh, h, bound⟩, ag⟩⟩
    refine .inr ⟨stagedSafe safe h, progress ag h.staged, fun d ordinary passive => ?_⟩
    by_cases external : RejectExternal d = true
    · simp only [external, ↓reduceIte]
      cases d <;> try contradiction
      case reapExternal pid => exact engine_reap_noExternalZombie pid h.staged.kernel.zombies
      case network id event =>
        exact engine_network_absent id event (by simpa only [KernelData.socket?, (kernelTables h).2] using noSocket id)
    simp only [external, ↓reduceIte]
    rcases h.every ag d with reject | ⟨rfl,y,go,_,h'⟩ | ⟨rfl,step',less,y,go,_,h'⟩ |
      ⟨rfl,_,y,go,_,_,kernel⟩ | ⟨file,a,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · simp [Composition.Step, step_reject.mp reject]
    · simp only [Composition.Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none,
        Bool.false_eq_true, ite_false]
      exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt], .inl trivial, n,
        ⟨y,rfl,⟨s,task,proc,status,stage,allowed,safe,only,owner,noSocket,fresh,h',bound⟩,ag.schedule go⟩, by simp [Ladder.productive]⟩
    · have spent := exitStagesLeft_nextStep (proc := proc) (status := status) less
      simp only [Composition.Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none,
        Bool.false_eq_true, ite_false]
      exact ⟨by simp [stagedCalls h], by simp [Composition.decodeAt], .inl trivial, _,
        ⟨y,rfl,⟨s,task,proc,status,step',allowed,safe,only,owner,noSocket,fresh,h',Nat.le_refl _⟩,ag.reply go⟩,
        by change _ + 1 ≤ n; omega⟩
    · rw [fresh] at go
      obtain ⟨entry, phase⟩ := h.pending
      have end_ := terminalSafe (final := y.machine) (status := status) (proc := proc)
        safe only h.found phase h.quiet (by rw [kernel]; exact .refl _)
      simp only [Composition.Step, (step_next go).1]
      exact ⟨by simp [stagedCalls h], by simp [Composition.decodeAt], terminalEventOfOutcome h.found allowed owner, end_.1,
        Composition.PendingCallAllowed.of_tasks_empty end_.2⟩
    · exact (ordinary file a rfl).elim
    · exact (external rfl).elim
    · exact passive.elim
  count := by
    rintro _ n d t es ⟨x,rfl,⟨⟨s,task,proc,status,stage,allowed,safe,only,owner,noSocket,fresh,h,bound⟩,ag⟩⟩ ordinary next
    rcases h.every ag d with reject | ⟨rfl,y,go,files,_⟩ | ⟨rfl,_,_,y,go,files,_⟩ |
      ⟨rfl,_,y,go,_,files,_⟩ | ⟨f,a,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp reject] at next; cases next
    · rw [(step_next go).1] at next; cases next; simp only [armedCount, armedTimers, files]; exact Nat.le_refl _
    · rw [(step_next go).1] at next; cases next; simp only [armedCount, armedTimers, files]; exact Nat.le_refl _
    · rw [(step_next go).1] at next; cases next; simp only [armedCount, armedTimers, files]; exact Nat.le_refl _
    · exact (ordinary f a rfl).elim
    · have reject := engine_network_absent (p := P) (s := x.machine) id ev
          (by simpa only [KernelData.socket?, (kernelTables h).2] using noSocket id)
      rw [reject] at next; cases next
    · exact (engine_externalPipeEnd_ne_next next).elim
  expiry := by
    rintro _ n file answers t ⟨x,rfl,⟨⟨s,task,proc,status,stage,allowed,safe,only,owner,noSocket,fresh,h,bound⟩,ag⟩⟩ next
    rcases ag.trigger_every file answers with reject | ⟨timer,st,dl,tm,found,target,_,go,_⟩
    · rw [step_reject.mp reject] at next; cases next
    · rw [(step_next go).1] at next
      cases next
      have found' : s.external.openFiles.openFiles.get? file = some timer := (kernelTables h).1 ▸ found
      exact ⟨_,rfl,⟨{s with external := expiredKernel s.external file st dl tm},task,proc,status,stage,allowed,
        BuildTokenizerSampler.safeAfterExpiry dl tm safe found' target,onlyTask_expiredKernel only _ _ _ _,owner,noSocket,fresh,
        expiryStage h _ _ _ _,bound⟩,ag.expired _ _ _ _⟩

theorem stageLiveOfStatus {l : Launch} {s : KernelState} {x : State Img.image} {task proc status stage} (allowed : Spec.Llama2c.Outcome status)
    (safe : Safe l.initial s l.tid l.ports) (only : OnlyTask s l.tid)
    (owner : ∀ t, s.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, s.external.socket? id = none) (fresh : proc.groupExit = none)
    (h : StagedFrom x s.external l.tid task proc status stage) (ag : Agrees Img.instrs.lifting x) :
    (stagedInvariant l).live x.machine (exitStagesLeft (stagedWork proc status stage)) :=
  ⟨x, rfl, ⟨s, task, proc, status, stage, allowed, safe, only, owner, absent, fresh, h, Nat.le_refl _⟩, ag⟩

theorem stageLive {l : Launch} {s : KernelState} {x : State Img.image} {task proc stage}
    (safe : Safe l.initial s l.tid l.ports) (only : OnlyTask s l.tid)
    (owner : ∀ t, s.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, s.external.socket? id = none) (fresh : proc.groupExit = none)
    (h : StagedFrom x s.external l.tid task proc (.exited 0) stage) (ag : Agrees Img.instrs.lifting x) :
    (stagedInvariant l).live x.machine (exitStagesLeft (stagedWork proc (.exited 0) stage)) :=
  stageLiveOfStatus (.inl rfl) safe only owner absent fresh h ag

/-- After a yield reply, the actual cleanup stages finish with no normal
return. The ordinary budget is the number of stages left. Each accepted
timer expiry spends one additional unit from the current armed count. -/
theorem finishStaged {l : Launch} {s : KernelState} {x : State Img.image} {task proc stage}
    (safe : Safe l.initial s l.tid l.ports) (only : OnlyTask s l.tid)
    (owner : ∀ t, s.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, s.external.socket? id = none) (fresh : proc.groupExit = none)
    (h : StagedFrom x s.external l.tid task proc (.exited 0) stage) (ag : Agrees Img.instrs.lifting x) :
    ToCut l (fun _ => False) x.machine (exitStagesLeft (stagedWork proc (.exited 0) stage) + armedCount x.machine.external) :=
  ExpiryContinuation.toCut ⟨stagedInvariant l, _, stageLive safe only owner absent fresh h ag, Nat.le_refl _⟩

theorem stageSite {l : Launch} {s n} (held : (stagedInvariant l).live s n) : SiteState l s := by
  obtain ⟨x,rfl,⟨⟨_,_,_,_,_,_,_,_,_,_,_,stage,_⟩,_⟩⟩ := held
  obtain ⟨task,found,phase,_⟩ := stage.staged.kernel.task
  exact SiteState.ofKernel found (by rw [phase]; intro h; cases h)

end ProvableZdr.Llama2c.Main.Exit
