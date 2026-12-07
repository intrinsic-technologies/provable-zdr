import ProvableZdr.Llama2c.Main.Exit.Stage

namespace ProvableZdr.Llama2c.Main.Exit

open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs

private structure PendingAt (l : Launch) (x : State Img.image) : Prop where
  call : ∃ f site cont stack regs, PendingCall x l.tid f site cont stack regs ∧
    callNumber regs = Syscalls.ExitGroup.number ∧ ((callArguments regs).arg1 = 0 ∨ (callArguments regs).arg1 = 1)
  ready : ExitReady x.machine.external l.tid
  safe : Safe l.initial x.machine l.tid l.ports
  only : OnlyTask x.machine l.tid
  owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId
  absent : ∀ id, x.machine.external.socket? id = none
  agree : Agrees Img.instrs.lifting x

private theorem pendingAdvance {l x} (at_ : PendingAt l x) : Composition.Advance x.machine := by
  obtain ⟨_,_,_,_,_,call,number,_⟩ := at_.call
  obtain ⟨_,_,alone,_⟩ := at_.ready.alone
  obtain ⟨y, go, _⟩ := call.reply_exitGroup at_.agree at_.ready.quiet number alone.found alone.group
    alone.alone at_.ready.positive alone.robust alone.namespaceReady alone.children alone.modeled
  exact ⟨[.reply [.value l.tid.val]], .inl (by simp [Ladder.trace, (step_next go).1, Ladder.exitStatus?])⟩

private def pendingInvariant (l : Launch) : ExpiryInvariant l (fun _ => False) where
  live s n := (stagedInvariant l).live s n ∨ ∃ x : State Img.image, x.machine = s ∧ PendingAt l x ∧ 5 ≤ n
  facts := by
    rintro _ _ (staged | ⟨x,rfl,pending,_⟩) before
    · exact (stagedInvariant l).facts staged before
    obtain ⟨_,_,_,_,regs,call,num,allowed⟩ := pending.call
    refine StateFacts.of_pendingCall_other call (by rw [num]; decide)
      (CallArgsOk.of_argsOk ?_ (by rw [num]; decide))
    rw [num, show Syscalls.ExitGroup.number.toNat = 231 from rfl]
    change ((callArguments regs).arg1 == 0 || (callArguments regs).arg1 == 1) = true
    rcases allowed with h | h <;> rw [h] <;> decide
  turn := by
    rintro s n (staged | ⟨x,rfl,pending,cost⟩)
    · rcases (stagedInvariant l).turn staged with impossible | ⟨safe, advance, classify⟩
      · exact .inl impossible
      refine .inr ⟨safe, advance, fun d other passive => ?_⟩
      have h := classify d other passive
      by_cases ext : RejectExternal d = true
      · simpa only [ext, ite_true] using h
      · simp only [ext, ↓reduceIte] at h ⊢
        exact h.extend (extra := 0) fun _ _ live => .inl live
    obtain ⟨_,_,_,_,regs,p,num,allowed⟩ := pending.call
    obtain ⟨task,proc,alone,fresh⟩ := pending.ready.alone
    obtain ⟨task',entry,selected,phase,_⟩ := p.entry
    obtain rfl := Option.some.inj (alone.found.symm.trans selected)
    have quiet := (pending.ready.quiet.task p.current alone.found).signals
    let status := ExitStatus.exited (((callArguments regs).arg1.setWidth 32).setWidth 8).toNat
    have outcome : Spec.Llama2c.Outcome status := by
      rcases allowed with h | h
      · exact .inl (by simp only [status,h]; rfl)
      · exact .inr (.inl (by simp only [status,h]; rfl))
    refine .inr ⟨pending.safe,pendingAdvance pending, fun d ordinary passive => ?_⟩
    by_cases ext : RejectExternal d = true
    · simp only [ext, ↓reduceIte]
      cases d <;> try contradiction
      case network id event => exact engine_network_absent id event (pending.absent id)
      case reapExternal pid => exact engine_reap_noExternalZombie pid alone.zombies
    simp only [ext, ↓reduceIte]
    rcases p.every_of pending.agree (p.reply_exitGroup_every pending.agree pending.ready.quiet num
        alone.found alone.group alone.alone pending.ready.positive alone.robust alone.namespaceReady
        alone.children alone.modeled) d with
      reject | ⟨rfl, go⟩ |
      ⟨ans,rfl,⟨_, y, go, ay, positions, kernel⟩ | ⟨_, y, go, _, _, kernel⟩⟩ |
      ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_, rfl, _⟩
    · simp [Composition.Step, step_reject.mp reject]
    · simp only [Composition.Step,(step_next go).1,Ladder.exitStatus?,List.findSome?_nil,
        Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ⟨by simp [Composition.callAt],by simp [Composition.decodeAt],.inl trivial,n,
        .inr ⟨x,rfl,pending,cost⟩, by simp [Ladder.productive]⟩
    · have stage := StagedFrom.start (status := status) alone phase quiet kernel ⟨_,positions ▸ p.position⟩
      simp only [Composition.Step,(step_next go).1,Ladder.exitStatus?,List.findSome?_nil,
        Option.isSome_none,Bool.false_eq_true,ite_false]
      refine ⟨exitCallsOfStatus p num allowed _,by simp [Composition.decodeAt],.inl trivial,_,
        .inl (stageLiveOfStatus outcome pending.safe pending.only pending.owner pending.absent fresh stage ay),?_⟩
      exact cost
    · rw [fresh] at go
      have final := terminalSafe (final := y.machine) (status := status) (proc := proc)
        pending.safe pending.only alone.found phase quiet (by rw [kernel]; exact .refl _)
      simp only [Composition.Step,(step_next go).1]
      exact ⟨exitCallsOfStatus p num allowed _,by simp [Composition.decodeAt], terminalEventOfOutcome alone.found outcome pending.owner,final.1,
        Composition.PendingCallAllowed.of_tasks_empty final.2⟩
    · exact (ordinary f a rfl).elim
    · exact (ext rfl).elim
    · exact (ext rfl).elim
    · exact passive.elim
  count := by
    rintro s n d t es (staged | ⟨x,rfl,pending,_⟩) ordinary next
    · exact (stagedInvariant l).count staged ordinary next
    obtain ⟨_,_,_,_,_,p,num,_⟩ := pending.call
    obtain ⟨task,proc,alone,_⟩ := pending.ready.alone
    obtain ⟨task',entry,found,phase,_⟩ := p.entry
    obtain rfl := Option.some.inj (alone.found.symm.trans found)
    have quiet := (pending.ready.quiet.task p.current alone.found).signals
    have files {a b : KernelData} (same : a.openFiles = b.openFiles) : armedCount a ≤ armedCount b := by
      simp only [armedCount, armedTimers, same, Nat.le_refl]
    rcases p.every_of pending.agree (p.reply_exitGroup_every pending.agree pending.ready.quiet num
        alone.found alone.group alone.alone pending.ready.positive alone.robust alone.namespaceReady
        alone.children alone.modeled) d with
      reject | ⟨_,go⟩ | ⟨_,rfl,⟨_,_,go,_,_,kernel⟩ | ⟨_,_,go,_,_,kernel⟩⟩ |
      ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp reject] at next; cases next
    · rw [(step_next go).1] at next; cases next; exact Nat.le_refl _
    · rw [(step_next go).1] at next; cases next; apply files; rw [kernel]
      exact startGroupExit_openFiles _ _ _ _ _ entry phase quiet
    · rw [(step_next go).1] at next; cases next; apply files; rw [kernel]
      exact (exitGroupKernel_facts _ _ _ _ _ entry alone.found phase quiet alone.alone).2.2
    · exact (ordinary f a rfl).elim
    · rw [engine_reap_noExternalZombie pid alone.zombies] at next; cases next
    · rw [engine_network_absent id event (pending.absent id)] at next; cases next
    · exact (engine_externalPipeEnd_ne_next next).elim
  expiry := by
    rintro s n file answers t (staged | ⟨x,rfl,pending,cost⟩) next
    · exact .inl ((stagedInvariant l).expiry staged next)
    obtain ⟨f,i,b,stack,regs,p,num,zero⟩ := pending.call
    rcases pending.agree.trigger_every file answers with reject | ⟨timer,st,dl,tm,found,target,_,go,_⟩
    · rw [step_reject.mp reject] at next; cases next
    · rw [(step_next go).1] at next; cases next
      exact .inr ⟨_,rfl,⟨⟨f,i,b,stack,regs,p.expired ..,num,zero⟩,pending.ready.expired,
        BuildTokenizerSampler.safeAfterExpiry dl tm pending.safe found target, onlyTask_expiredKernel pending.only _ _ _ _,
        pending.owner,pending.absent,pending.agree.expired _ _ _ _⟩,cost⟩

/-- The pending exit_group(0) admits every scheduler decision, including yielding the
call and firing inherited timers. Productive steps consume the terminal budget. -/
theorem finishPendingOfStatus {l : Launch} {x : State Img.image} {f site cont stack regs}
    (ag : Agrees Img.instrs.lifting x) (p : PendingCall x l.tid f site cont stack regs)
    (num : callNumber regs = Syscalls.ExitGroup.number) (allowed : (callArguments regs).arg1 = 0 ∨ (callArguments regs).arg1 = 1)
    (ready : ExitReady x.machine.external l.tid) (safe : Safe l.initial x.machine l.tid l.ports)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none) :
    ToCut l (fun _ => False) x.machine (5 + armedCount x.machine.external) :=
  ExpiryContinuation.toCut ⟨pendingInvariant l, 5, .inr ⟨x,rfl,
    ⟨⟨f,site,cont,stack,regs,p,num,allowed⟩,ready,safe,only,owner,absent,ag⟩,Nat.le_refl _⟩, Nat.le_refl _⟩

theorem finishPending {l : Launch} {x : State Img.image} {f site cont stack regs}
    (ag : Agrees Img.instrs.lifting x) (p : PendingCall x l.tid f site cont stack regs)
    (num : callNumber regs = Syscalls.ExitGroup.number) (zero : (callArguments regs).arg1 = 0)
    (ready : ExitReady x.machine.external l.tid) (safe : Safe l.initial x.machine l.tid l.ports)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none) :
    ToCut l (fun _ => False) x.machine (5 + armedCount x.machine.external) :=
  finishPendingOfStatus ag p num (.inl zero) ready safe only owner absent

theorem exitGroupSitesOfStatus {l : Launch} {x : State Img.image} {f site cont stack regs}
    (ag : Agrees Img.instrs.lifting x) (p : PendingCall x l.tid f site cont stack regs)
    (num : callNumber regs = Syscalls.ExitGroup.number) (allowed : (callArguments regs).arg1 = 0 ∨ (callArguments regs).arg1 = 1)
    (ready : ExitReady x.machine.external l.tid) (safe : Safe l.initial x.machine l.tid l.ports)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none) :
    ExitPath l x.machine (5 + armedCount x.machine.external) := by
  refine ⟨finishPendingOfStatus ag p num allowed ready safe only owner absent,?_⟩
  apply SiteTrace.ofExpiryInvariant (pendingInvariant l) (n:=5) _ (.inr ⟨x,rfl,
    ⟨⟨f,site,cont,stack,regs,p,num,allowed⟩,ready,safe,only,owner,absent,ag⟩,Nat.le_refl _⟩)
  rintro s n (staged | ⟨y,rfl,h,_⟩)
  · exact stageSite staged
  · obtain ⟨_,_,_,_,_,call,_,_⟩ := h.call
    obtain ⟨_,_,found,phase,_⟩ := call.entry
    exact SiteState.ofKernel found (by rw [phase]; intro h; cases h)

theorem exitGroupSites {l : Launch} {x : State Img.image} {f site cont stack regs}
    (ag : Agrees Img.instrs.lifting x) (p : PendingCall x l.tid f site cont stack regs)
    (num : callNumber regs = Syscalls.ExitGroup.number) (zero : (callArguments regs).arg1 = 0)
    (ready : ExitReady x.machine.external l.tid) (safe : Safe l.initial x.machine l.tid l.ports)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none) :
    ExitPath l x.machine (5 + armedCount x.machine.external) :=
  exitGroupSitesOfStatus ag p num (.inl zero) ready safe only owner absent

end ProvableZdr.Llama2c.Main.Exit
