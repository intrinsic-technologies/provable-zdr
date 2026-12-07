import ProvableZdr.Llama2c.MapWeights.KilledGame
import ProvableZdr.Llama2c.MapWeights.ImmediateStore
import ProvableZdr.Llama2c.MapWeights.MapperObserve
import ProvableZdr.Llama2c.MapWeights.StoreCursor

namespace ProvableZdr.Llama2c.MapWeights.FaultExit
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c
open Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Llama2c.Main.Exit

/-- The source observations and kernel facts needed at a faulting store. -/
structure StoreState (l : Launch) (x : State Img.image) : Prop where
  safe : Safe l.initial x.machine l.tid l.ports
  agree : Agrees Img.instrs.lifting x
  only : OnlyTask x.machine l.tid
  quiet : Quiet x.machine.external
  process : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId
  sockets : ∀ id, x.machine.external.socket? id = none
  cursor : ∃ u, Running x l.tid u ∧ StoreCursor l u

private theorem killedEvent {l : Launch} {pid : ProcessId} (owner : pid = l.tid.toProcessId) :
    ExitedAmong l.initial l.tid [.exit pid (.killed Signal.SIGSEGV true)] := by
  obtain ⟨program,choice,_,_,loaded⟩ := l.ok.loaded
  obtain ⟨interpreter,built⟩ := load_eq_build program input l.launch choice l.tid loaded
  obtain ⟨task,found,_,_,group,_⟩ := build_task program input l.launch choice l.tid interpreter
  rw [← built] at found
  refine ⟨task,_,[],found,.inr (.inr ⟨Signal.SIGSEGV,by decide,true,rfl⟩),by simp,?_⟩
  simp only [List.nil_append,owner,group]

inductive StoreRun (l : Launch) (x : State Img.image) (i : StepInputs) : Prop where
  | exited {y es} (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y es)
      (done_ : (Ladder.exitStatus? es).isSome = true) (events : ExitedAmong l.initial l.tid es)
      (safe : Safe l.initial y.machine l.tid l.ports) (count : armedCount y.machine.external = armedCount x.machine.external)
      (gone : ∀ id, y.machine.external.task? id = none)
  | staged {y es} (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y es)
      (valid : (Ladder.exitStatus? es).isSome = false) (traps : Traps l.initial l.tid es)
      (live : stageLive l y.machine 4) (count : armedCount y.machine.external = armedCount x.machine.external)

theorem StoreState.run {l x} (h : StoreState l x) (i : StepInputs) : StoreRun l x i := by
  obtain ⟨u,run,cert⟩ := h.cursor
  obtain ⟨f⟩ := cert.cert (.start _)
  have memory := (h.agree.running run).1
  have single := memory ▸ f.alone
  obtain ⟨task,found,user⟩ := run.user
  obtain rfl := Option.some.inj (found.symm.trans single.found)
  have quiet := (h.quiet _ _ single.found).signals
  have ev := killedEvent (l:=l) (h.process f.task single.found)
  by_cases clear : f.task.clearChildTid = 0
  · obtain ⟨y,go,safe,count,gone⟩ := immediateStore h.agree run f h.safe user quiet clear i
    apply StoreRun.exited go rfl _ safe count gone
    obtain ⟨start,status,traps,found,allowed,kept,atEnd⟩ := ev
    refine ⟨start,status,.trap l.tid (pushTrapAt f.form.addr)::traps,found,allowed,?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | old
      · exact ⟨_,rfl⟩
      · exact kept _ old
    · exact congrArg (List.cons (.trap l.tid (pushTrapAt f.form.addr))) atEnd
  · obtain ⟨y,go,_,_,kernel,_,ag,_,staged⟩ := f.staged h.agree run clear i
    apply StoreRun.staged go rfl
    · obtain ⟨start,_,_,first,_⟩ := ev
      exact ⟨start,first,fun e he => ⟨_,List.mem_singleton.mp he⟩⟩
    · exact ⟨y,x.machine,f.task,f.proc,f.form.addr,.enter,rfl,ag,
        ⟨h.safe,single,user,quiet,h.sockets,ev⟩,staged,Nat.le_refl _⟩
    · rw [kernel]
      exact observedCount (observedAtStart user quiet)

theorem StoreState.observed {l x} (h : StoreState l x) (i : StepInputs) : Observed l x.machine (.run i) := by
  obtain ⟨t,run,cert⟩ := h.cursor
  exact mapperRunObserved h.agree run cert.name i

theorem StoreState.advance {l x} (h : StoreState l x) : Composition.Advance x.machine := by
  let i : StepInputs := {}
  cases h.run i with
  | exited go done_ _ _ _ =>
    exact ⟨[.run i],.inl (by simp only [Ladder.trace,(step_next go).1,done_,ite_true])⟩
  | staged go valid _ _ _ =>
    refine ⟨[.run i],.inr ⟨by simp only [Ladder.trace,(step_next go).1,valid,Bool.false_eq_true,ite_false],?_⟩⟩
    decide

theorem StoreState.other {l x} (h : StoreState l x) {d}
    (env : ∀ file a, d ≠ .trigger file a) (notRun : ∀ i, d ≠ .run i) (passive : NoOutsidePipeActions d) :
    Engine.step P x.machine d = .reject ∨ (∃ t, d = .schedule t ∧ Engine.step P x.machine d = .next x.machine []) := by
  obtain ⟨t,run,cert⟩ := h.cursor
  obtain ⟨task,hit,user⟩ := run.user
  cases d with
  | schedule id =>
    by_cases same : id = l.tid
    · subst id
      exact .inr ⟨l.tid,rfl,(step_next (h.agree.schedule_current run.current hit (.inl user))).1⟩
    · apply Or.inl (engine_schedule_absent _)
      cases p : x.machine.external.task? id with
      | none => rfl
      | some task => exact (same (h.only id task p)).elim
  | reply a => exact .inl (engine_reply_user a run.current hit user)
  | resume id a =>
    apply Or.inl (engine_resume_notBlocked id a _)
    intro u found entry wait blocked
    obtain rfl := h.only id u found
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at blocked; contradiction
  | reapExternal pid =>
    obtain ⟨f⟩ := cert.cert (.start _)
    have single := (h.agree.running run).1 ▸ f.alone
    exact .inl (engine_reap_noExternalZombie pid single.zombies)
  | network id ev => exact .inl (engine_network_absent id ev (h.sockets id))
  | trigger file a => exact (env file a rfl).elim
  | run i => exact (notRun i rfl).elim
  | externalPipeEnd _ => exact passive.elim

/-- An accepted step is no outside pipe-end action (`engine_externalPipeEnd_ne_next`). -/
theorem passive_of_next {s : KernelState} {d : Decision} {t : KernelState} {es : List Event}
    (h : Engine.step P s d = .next t es) : NoOutsidePipeActions d := by
  cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next h).elim

theorem StoreState.expiry {l x k file answers} (h : StoreState l x)
    (accept : Engine.step P x.machine (.trigger file answers) = .next k []) :
    ∃ y, y.machine = k ∧ StoreState l y := by
  rcases h.agree.trigger_every file answers with rejected | ⟨timer,st,dl,tm,found,target,armed,go,_⟩
  · rw [step_reject.mp rejected] at accept; cases accept
  · rw [(step_next go).1] at accept; cases accept
    obtain ⟨u,run,cert⟩ := h.cursor
    refine ⟨_,rfl,Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry dl tm h.safe found target,h.agree.expired _ _ _ _,
      onlyTask_expiredKernel h.only _ _ _ _,h.quiet,h.process,h.sockets,_,run.expired _ _ _ _,?_⟩
    have store := (h.agree.running run).1
    have sh := (Shifted.start u).afterTimer tm (by rw [store]; exact found) target armed
    rw [store] at sh
    exact cert.shifted sh

end ProvableZdr.Llama2c.MapWeights.FaultExit
