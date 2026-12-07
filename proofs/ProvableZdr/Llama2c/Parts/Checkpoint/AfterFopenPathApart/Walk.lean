import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Musl.Stdio.LibraryWalk
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart.Closure
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart.Replies

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng.ScratchDepth.Interior
open Img Musl.Stdio Musl.Stdio.Interior Musl.Stdio.FopenFcloseHandoff Llama2c.ReadCheckpoint.CheckpointNative
open Llama2c.ReadCheckpoint.CheckpointReadObligations

private theorem runSyscall {tid outer x y t args k f F site cont stack input}
    (loc : fopenCertificate.Location tid outer x) (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (inst : t.step image = .kernel args k (.block f site cont stack))
    (siteOk : SysCall image f F site cont)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    fopenCertificate.Location tid outer y := by
  have here := loc.running run
  obtain ⟨task,found,user⟩ := run.user
  obtain ⟨z,step,_,_,regs,pending,_,_⟩ := ag.run_call instrs run inst siteOk input
  rw [go] at step
  cases step
  obtain ⟨_,eqn⟩ | ⟨_,eqn,_⟩ := Thread.step_kernel inst <;> cases eqn
  obtain ⟨body,block,calls⟩ := siteOk.block.callsSys
  have hat := (running_relation ag run).boundary
  have codeAt := hat.kernel_sys_code inst (hat.callsSys_body siteOk.func block calls)
  have store := (running_relation ag run).store
  have actual := (ag.run_syscall run.current run.position found user
    (by simpa only [Thread.withStore_eq_self store] using inst) codeAt input).1
  change step image instrs.knows x (.run input) = .next y [] at go
  rw [go] at actual
  cases actual
  exact .pending pending.position here.fn here.callers (ag.machine ⟨_,_,run.position⟩).2.2.lstar

private theorem replyLocation {α tid outer x y args F f site cont stack P regs k answers u n acc}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (loc : fopenCertificate.Location tid outer x)
    (call : CallAt instrs.lifting tid args F f site cont stack P x regs k)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y [])
    (run : Running y tid u) (only : OnlyTask y.machine tid) (tail : Suffix tid obs Q n acc u)
    (end_ : ∀ {a t}, Q a t → ∃ o, ReturnThread image outer o t) : fopenCertificate.Location tid outer y := by
  obtain ⟨member,frames⟩ := loc.suspended call.pending.position
  rcases replyLanding call.pending go run with ⟨b,_,en⟩ | signal
  · obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
    exact .user run ⟨member,frames⟩
  · have clear := suffixClean (floor := sizeOf outer) tail (call.agrees.reply go) run only (by
      intro a t h marked
      obtain ⟨_,_,_,_,stackEq,_⟩ := end_ h
      have lt := markedSize marked
      rw [stackEq] at lt
      exact (Nat.lt_irrefl _) lt)
    exact (clear (signal ▸ handlerMarked (callers_sizeOf_le frames))).elim

variable {α : Type} {l : Launch} {obs : KernelState → Decision → List α}
  {Q : List α → Thread KernelData → Prop} {outer : List (Frame KernelData)}

private theorem userRun {x y n acc actual source input}
    (facts : CallFacts x.machine.external)
    (end_ : ∀ {a t}, Q a t → ∃ o, ReturnThread image outer o t)
    (loc : fopenCertificate.Location l.tid outer x) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid actual) (only : OnlyTask x.machine l.tid)
    (shift : Shifted source actual) (tail : Suffix l.tid obs Q n acc source)
    (before : ¬ AllocatorRetDecision l outer x (.run input))
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    CallFacts y.machine.external ∧ Cursor l.tid obs Q y ∧ fopenCertificate.Location l.tid outer y := by
  have rel := running_relation ag run
  have orig := shift.boundary rel.boundary
  have member := (loc.running run).fn
  have srcMember : fopenCertificate.Member source.fn := by obtain ⟨_,_,rfl⟩ := shift; exact member
  have local_ := fopenLocal orig srcMember
  have within : ∀ o, ¬ ReturnThread image outer o actual := fun o ret => before ⟨_,_,o,rfl,run,ret⟩
  cases tail with
  | stop h =>
    obtain ⟨o,ret⟩ := end_ h
    obtain ⟨o',actualRet⟩ := shift.returned local_ ret
    exact (within o' actualRet).elim
  | step inst rest =>
    obtain ⟨u,next,shift'⟩ := shift.next local_ inst
    have inside := ClosureCertificate.nextFunction (loc.running run) rel.boundary within next
    obtain ⟨z,step,run',agree⟩ := instrs.run_step next ag run input
    rw [go] at step; cases step
    have store := thread_step_store next
    rw [rel.store,(running_relation agree run').store] at store
    have one : OnlyTask y.machine l.tid := fun i k h => only i k (by rw [store] at h; exact h)
    exact ⟨facts.next ag run agree run' next,.user agree run' one shift' rest,.user run' inside⟩
  | @call _ _ _ args k f F site cont stack P keep inst siteOk ready every rest =>
    have next := shift.syscall orig inst siteOk
    have where_ := runSyscall loc ag run next siteOk go
    obtain ⟨z,step,ag',phase,regs,pending,num,live⟩ := ag.run_call instrs run next siteOk input
    rw [go] at step; cases step
    have call : CallAt instrs.lifting l.tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag',pending,num,live,phase.onlyTask only,rel.store ▸ shift.ready keep ready,phase⟩
    exact ⟨facts.phase phase,.pending keep call every rest,where_⟩

private theorem triggerFacts {x y : State image} {f a} (ag : Agrees instrs.lifting x)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.trigger f a) = .next y []) :
    CallFacts y.machine.external := by
  rcases ag.trigger_every f a with reject | ⟨_,st,dl,tm,_,_,_,next,_⟩
  · rw [reject] at go; contradiction
  rw [next] at go; cases go
  exact facts.expiry ..

private abbrev FopenEnd (l : Launch) (a : Fopen.Context) (outer : List (Frame KernelData)) :=
  CallsEnd (K := instrs.knows) image (Fopen.timerSpec l.tid) a outer l.tid genericRecordReply []

private theorem advance {x y d} {a : Fopen.Context} {args k}
    (pre : (Fopen.timerSpec l.tid).pre a args k)
    (end_ : ∀ {log t}, FopenEnd l a outer log t → ∃ o, ReturnThread image outer o t)
    (facts : CallFacts x.machine.external)
    (cur : Cursor l.tid genericRecordReply (FopenEnd l a outer) x)
    (loc : fopenCertificate.Location l.tid outer x)
    (before : ¬ AllocatorRetDecision l outer x d)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    CallFacts y.machine.external ∧ Cursor l.tid genericRecordReply (FopenEnd l a outer) y ∧
      fopenCertificate.Location l.tid outer y := by
  cases cur with
  | user ag run only shift tail =>
    have here := Cursor.user ag run only shift tail
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run input => exact userRun facts end_ loc ag run only shift tail before go
    | trigger f a => exact ⟨triggerFacts ag facts go,here.trigger go,loc.trigger ag go⟩
    | schedule u =>
      by_cases same : u = l.tid
      · subst u; rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact ⟨facts,here,loc⟩
      · have absent : x.machine.external.task? u = none := by
          cases lookup : x.machine.external.task? u with
          | none => rfl
          | some t => exact (same (only _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | reply a => rw [vm_reject (engine_reply_user a run.current found user)] at go; contradiction
    | resume u a =>
      have reject := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u a (by
        intro task' looked e wait blocked
        obtain rfl := only u task' looked
        rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    | network id ev => rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go; contradiction
    | externalPipeEnd _ => exact (engine_externalPipeEnd_ne_next (step_next go).1).elim
  | pending keeps call every rest =>
    have here := Cursor.pending keeps call every rest
    rcases call.pending.any call.agrees d with reject | ⟨_,same⟩ | ⟨a,rfl⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [go] at reject; contradiction
    · rw [same] at go; cases go; exact ⟨facts,here,loc⟩
    · rcases (every _ _ _ call).every a with reject | ⟨z,u,step,run,only,_⟩
      · rw [go] at reject; contradiction
      rw [go] at step; cases step
      have more := rest _ _ _ a y u call go run
      exact ⟨replyFacts pre call.agrees call.pending facts go run only more,.user (call.agrees.reply go) run only (.start _) more,replyLocation loc call go run only more end_⟩
    · exact ⟨triggerFacts call.agrees facts go,here.trigger go,loc.trigger call.agrees go⟩
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go; contradiction
    · exact (engine_externalPipeEnd_ne_next (step_next go).1).elim

/-- The native call suffix and its saved continuations stay inside the checked graph. -/
theorem memberAt {a : Fopen.Context} {v ds} {x : State image} {t outer now y}
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (entry : CallEntry l "fopen" v ds x t outer)
    (inside : AllocatorInterior l instrs ds x outer now y) :
    fopenCertificate.Location l.tid outer y := by
  let Q := FopenEnd l a outer
  have end_ {log t} (h : Q log t) : ∃ o, ReturnThread image outer o t := by
    rcases h with ⟨F,o,_,found,last,stack,ret,_⟩ | ⟨_,_,exit,_⟩
    · exact ⟨o,F,found,last,stack,ret⟩
    · exact exit.elim
  obtain ⟨n,budget⟩ := fopenTimerContract l.tid ((Fopen.timerSpec l.tid).size a)
  obtain ⟨t',en,seg⟩ := budget a v x.machine.external (Nat.le_refl _) pre outer
  have eq := Option.some.inj (en.symm.trans entry.enter)
  subst t'
  obtain ⟨_,prog,_,init⟩ := seg instrs.knows instrs.lifting l.tid entry.running.current entry.only _ genericRecordReply []
  have trace := prog.callSteps n [] t init
  have state : CallFacts y.machine.external ∧ Cursor l.tid genericRecordReply Q y ∧
      fopenCertificate.Location l.tid outer y := by
    induction inside with
    | entryState _ _ =>
      obtain ⟨_,_,single,_,_⟩ := entry.kernel.staged
      refine ⟨⟨entry.kernel.quiet.current,entry.kernel.noKvm,entry.kernel.socketAbsent,single.zombies⟩,
        .user entry.agrees entry.running entry.only (.start _) trace,.user entry.running ?_⟩
      obtain ⟨_,_,_,_,eqt⟩ := Thread.enterFn_eq_some entry.enter
      rw [eqt]
      exact ⟨(by decide +kernel : fopenCertificate.Member "fopen"),.root⟩
    | step _ before go ih => exact advance pre end_ ih.1 ih.2.1 ih.2.2 before go
  exact state.2.2

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart
