import ProvableZdr.Mallocng.ScratchDepth.Interior.FirstReturn

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

theorem WalkState.environment {i x} (st : WalkState i x) :
    Agrees instrs.lifting x ∧ OnlyTask x.machine i.tid ∧ CallFacts x.machine.external := by
  cases st with
  | user ag _ only facts _ _ _ _ => exact ⟨ag,only,facts⟩
  | pending facts _ call _ _ _ _ => exact ⟨call.agrees,call.alone,facts⟩

theorem WalkState.repliedRunning {i x y a} (st : WalkState i x)
    (go : (linuxUserVM image instrs.knows).step x (.reply a) = .next y []) : ∃ u, Running y i.tid u := by
  cases st with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task,found,user⟩ := run.user
    rw [vm_reject (engine_reply_user a run.current found user)] at go
    contradiction
  | pending _ _ call every _ _ _ =>
    rcases (every _ _ _ call).every a with reject | ⟨z,u,accepted,run,_⟩
    · rw [reject] at go; contradiction
    rw [go] at accepted; cases accepted
    exact ⟨u,run⟩

theorem FirstCursor.trigger {i outer acc x y file answers} (cursor : FirstCursor i outer acc x)
    (ag : Agrees instrs.lifting x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) : FirstCursor i outer acc y := by
  rcases ag.trigger_every file answers with reject | ⟨_,st,dl,tm,found,target,armed,next,_⟩
  · rw [reject] at go; contradiction
  rw [next] at go; cases go
  cases cursor with
  | @user src t n run shift tail =>
    have store : t.cursor.store = x.machine.external := (running_relation ag run).store
    have actual := run.expired file st dl tm
    rw [←store] at actual
    exact .user (t := t.withStore _) actual (shift.afterTimer tm (store.symm ▸ found) target armed) tail
  | pending keeps call every tail => exact .pending keeps (call.expired instrs keeps tm found target armed) every tail

theorem FirstCursor.step {i j : Invocation} {outer x y d acc} (empty : i.outer = []) (tid : j.tid = i.tid)
    (cursor : FirstCursor i outer acc x) (full : WalkState j x)
    (loc : ∀ t, Running x i.tid t → ExpiryLocal code t.cursor.body)
    (before : ∀ input t o, d = .run input → Running x i.tid t → ¬ ReturnThread image outer o t)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    FirstCursor i outer (replyAfter acc x.machine d) y := by
  obtain ⟨ag,only,facts⟩ := full.environment
  rw [tid] at only
  cases cursor with
  | @user src t n run shift tail =>
    have here := FirstCursor.user run shift tail
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run input =>
      have localSrc : ExpiryLocal code src.cursor.body := by
        have actualLoc := loc _ run
        obtain ⟨_,_,rfl⟩ := shift
        exact actualLoc
      exact FirstCursor.userRun empty ag run only shift tail localSrc (fun o => before input _ o rfl run) go
    | schedule u =>
      by_cases chosen : u = i.tid
      · subst u; rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact here
      · have absent : x.machine.external.task? u = none := by
          cases lookup : x.machine.external.task? u with
          | none => rfl
          | some v => exact (chosen (only _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | reply a => rw [vm_reject (engine_reply_user a run.current found user)] at go; contradiction
    | resume u a =>
      have reject := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u a (by
        intro task' looked e wait blocked
        obtain rfl := only u task' looked
        rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | trigger f a => exact here.trigger ag go
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    | network id event => rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go; contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
  | pending keeps call every tail =>
    rcases call.pending.any ag d with reject | ⟨rfl,same⟩ | ⟨a,rfl⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ |
      ⟨_,rfl,never⟩
    · rw [go] at reject; contradiction
    · rw [same] at go; cases go; exact .pending keeps call every tail
    · exact FirstCursor.reply call every tail facts (tid ▸ full.repliedRunning go) go
    · exact (FirstCursor.pending keeps call every tail).trigger ag go
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go; contradiction
    · exact (never _ _ go).elim

end ProvableZdr.Mallocng.ScratchDepth.Interior
