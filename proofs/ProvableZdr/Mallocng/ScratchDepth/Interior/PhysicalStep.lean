import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalWalk

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img

private theorem user_run {i : Invocation} {x y source actual n acc input}
    (ag : Agrees instrs.lifting x) (run : Running x i.tid actual) (solo : OnlyTask x.machine i.tid)
    (facts : CallFacts x.machine.external) (shift : Shifted source actual) (suffix : i.Suffix n acc source)
    (active : Active imageLayout i.sp i.outer actual x.machine) (callers : Callers imageLayout.member i.outer actual.stack)
    (before : ∀ o, ¬ ReturnThread image i.outer o actual)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) : WalkState i y := by
  have rel := running_relation ag run
  have member : imageLayout.member actual.fn := by
    obtain ⟨_,_,_,_,_,_,mem,_⟩ := active
    exact mem
  have orig := shift.boundary rel.boundary
  have loc := cursor_local orig (shift.member member)
  have live := i.usable shift rel.boundary suffix member
  cases suffix with
  | stop endAt =>
    obtain ⟨o,ret⟩ := i.returned endAt
    obtain ⟨o',ret'⟩ := shift.returned loc ret
    exact (before o' ret').elim
  | step native tail =>
    obtain ⟨u,next,shift'⟩ := shift.next loc native
    rcases ag.lone_running instrs run solo next (.run input) with reject | ⟨bad,_⟩ |
      ⟨_,z,eqn,step,run',ag',solo',_⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩
    · rw [go] at reject; contradiction
    · contradiction
    · cases eqn; rw [go] at step; cases step
      have after := (running_relation ag' run').boundary
      obtain ⟨active',callers'⟩ := nativeNext (i.usable shift' after tail) rfl active callers rel after before next (step_next go).1
      exact .user ag' run' solo' (facts.next ag run ag' run' next) shift' tail active' callers'
    all_goals contradiction
  | @call _ _ _ args k f F site cont stack P keep step siteOk ready reply tail =>
    have physical := shift.syscall orig step siteOk
    obtain ⟨z,next,ag',phase,regs,pending,num,kept⟩ := ag.run_call instrs run physical siteOk input
    rw [go] at next; cases next
    have held := suspend_call active rel.boundary live physical siteOk pending kept
    have call : CallAt instrs.lifting i.tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag',pending,num,kept,phase.onlyTask solo,rel.store ▸ shift.ready keep ready,phase⟩
    have stackEq : stack = actual.stack := by
      rcases Thread.step_kernel physical with ⟨_,eqn⟩ | ⟨_,eqn,_⟩ <;> cases eqn
      rfl
    exact .pending (facts.phase phase) keep call reply tail held (stackEq.symm ▸ callers)

/-- Follow any decision accepted before the matching outer RET. Scheduling at
    the RET and timer delivery there retain the same physical upper bound. -/
theorem WalkState.step {i x y d} (state : WalkState i x)
    (before : ∀ input t o, d = .run input → Running x i.tid t → ¬ ReturnThread image i.outer o t)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) : WalkState i y := by
  cases state with
  | user ag run only facts shift tail active callers =>
    have here := WalkState.user ag run only facts shift tail active callers
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run input => exact user_run ag run only facts shift tail active callers (fun o => before input _ o rfl run) go
    | schedule u =>
      by_cases chosen : u = i.tid
      · subst u
        rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact here
      · have absent : x.machine.external.task? u = none := by
          cases lookup : x.machine.external.task? u with
          | none => rfl
          | some v => exact (chosen (only _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | reply answers => rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
    | resume u answers =>
      have reject := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u answers (by
        intro task' looked entry wait blocked
        obtain rfl := only u task' looked
        rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | trigger file answers => exact here.trigger go
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    | network id event => rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go; contradiction
    | externalPipeEnd id => exact (externalPipeEnd_ne_next go).elim
  | pending facts keeps call reply tail held callers =>
    rcases call.pending.any call.agrees d with reject | ⟨_,same⟩ | ⟨answers,rfl⟩ |
      ⟨file,answers,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨id,rfl,_⟩
    · rw [reject] at go; contradiction
    · rw [same] at go; cases go; exact .pending facts keeps call reply tail held callers
    · exact WalkState.reply facts call (reply _ _ _ call) (fun u run => tail _ _ _ answers y u call go run) held callers go
    · exact (WalkState.pending facts keeps call reply tail held callers).trigger go
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go; contradiction
    · exact (externalPipeEnd_ne_next go).elim

end ProvableZdr.Mallocng.ScratchDepth.Interior
