import ProvableZdr.Llama2c.Main.Cleanup.ReleaseSpan
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Cleanup

/-- At one ordinary instruction, the decision prefix may grow through
schedules or accepted timers before the actual run. -/
structure Instruction (l : Launch) (site : Site) (outer : KernelState) (reserve : Nat)
    (I : List Decision → State Img.image → Prop) : Prop where
  state : ∀ {p x}, I p x → atPrefix l p=x.machine
  safe : ∀ {p x}, I p x → Safe l.initial x.machine l.tid l.ports
  pipe : ∀ {p x}, I p x → PipeFrame l x.machine
  kernel : ∀ {p x}, I p x → KernelFacts l x.machine
  sites : ∀ {p x}, I p x → SiteFacts l p
  thread : ∀ {p x}, I p x → Agrees Img.instrs.lifting x ∧ OnlyTask x.machine l.tid ∧
    ∃ u v, Running x l.tid u ∧ u.step Img.image=.next v
  idle : ∀ {p x d y}, I p x → ((∃ tid, d=.schedule tid) ∨ (∃ f a, d=.trigger f a)) →
    (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] → I (p++[d]) y
  run : ∀ {p x i y}, I p x → (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
    Observed l x.machine (.run i) ∧ RowSuffix l site outer reserve (p++[.run i]) y

variable {l : Launch} {site : Site} {outer : KernelState} {reserve : Nat} {I : List Decision → State Img.image → Prop}

private inductive Motion (l : Launch) (site : Site) (outer : KernelState) (reserve : Nat)
    (I : List Decision → State Img.image → Prop) (p : List Decision) (x : State Img.image) : Decision → Prop where
  | reject {d} : Engine.step P x.machine d=.reject → Motion l site outer reserve I p x d
  | schedule {tid} : (linuxUserVM Img.image Img.instrs.knows).step x (.schedule tid)=.next x [] →
      I (p++[.schedule tid]) x → Motion l site outer reserve I p x (.schedule tid)
  | expire {f a y} : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger f a)=.next y [] →
      I (p++[.trigger f a]) y → armedCount y.machine.external<armedCount x.machine.external →
      Motion l site outer reserve I p x (.trigger f a)
  | run {i y} : (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
      y.machine.external.openFiles=x.machine.external.openFiles → Observed l x.machine (.run i) →
      RowSuffix l site outer reserve (p++[.run i]) y → Motion l site outer reserve I p x (.run i)

private theorem Instruction.motion (a : Instruction l site outer reserve I) {p x} (h : I p x) (d : Decision)
    (passive : NoOutsidePipeActions d) : Motion l site outer reserve I p x d := by
  obtain ⟨ag,only,u,v,run,inst⟩ := a.thread h
  rcases ag.lone_running Img.instrs run only inst d with reject|⟨rfl,sched⟩|⟨i,y,rfl,go,_,_,_,same⟩|
      ⟨f,ans,rfl,_⟩|⟨pid,rfl,_⟩|⟨id,ev,rfl,_⟩|⟨_,rfl,_⟩
  · exact .reject (step_reject.mp reject)
  · exact .schedule sched (a.idle h (.inl ⟨_,rfl⟩) sched)
  · exact .run go same.openFiles (a.run h go).1 (a.run h go).2
  · rcases ag.trigger_every f ans with rej|⟨_,_,_,_,_,_,_,go,spent⟩
    · exact .reject (step_reject.mp rej)
    · exact .expire go (a.idle h (.inr ⟨_,_,rfl⟩) go) (by omega)
  · obtain ⟨_,_,one,_,_⟩ := (a.kernel h).staged
    exact .reject (engine_reap_noExternalZombie pid one.zombies)
  · exact .reject (engine_network_absent id ev ((a.kernel h).socketAbsent id))
  · exact passive.elim

/-- One ordinary instruction has productive rank one. A schedule keeps that
rank, a successful trigger spends a timer, and the run resumes the suffix. -/
private theorem Instruction.span (a : Instruction l site outer reserve I) :
    ReleaseSpan l site outer reserve (fun p x n => I p x ∧ n=1) where
  state := fun h => a.state h.1
  sites := fun h => a.sites h.1
  facts := fun h => by
    obtain ⟨ag,_,_,_,run,_⟩ := a.thread h.1
    exact StateFacts.of_running ag run
  safe := fun h => a.safe h.1
  pipe := fun h => a.pipe h.1
  quiet := by
    rintro _ _ _ e ⟨h,_⟩ ⟨_,⟨task,atTask,phase⟩,_⟩
    obtain ⟨_,_,u,_,run,_⟩ := a.thread h
    obtain ⟨t,found,user⟩ := run.user
    cases Option.some.inj (found.symm.trans atTask)
    simp [user] at phase
  advance := by
    rintro _ _ _ ⟨h,_⟩
    obtain ⟨ag,_,u,v,run,inst⟩ := a.thread h
    obtain ⟨_,go,_⟩ := Img.instrs.run_step inst ag run {}
    exact advanceOfProductive (step_next go).1 rfl
  ordinary := by
    rintro _ _ _ ⟨h,rfl⟩ d passive regular
    cases a.motion h d passive with
    | reject bad => exact .inl bad
    | schedule step held =>
      exact .inr ⟨_,step,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
        Nat.le_refl _,.inl ⟨1,⟨held,rfl⟩,by simp [Ladder.productive]⟩⟩
    | expire _ _ _ => exact (regular trivial).elim
    | run step same obs suffix =>
      exact .inr ⟨_,step,obs,by simp only [armedCount,armedTimers,same,Nat.le_refl],
        .inr ⟨suffix,by simp [Ladder.productive]⟩⟩
  environment := by
    rintro _ _ _ d ⟨h,rfl⟩ external
    cases a.motion h d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact external) with
    | reject bad => exact .inl bad
    | schedule _ _ | run _ _ _ _ => contradiction
    | expire step held spent => exact .inr ⟨_,_,_,rfl,step,⟨held,rfl⟩,spent⟩

theorem Instruction.prepend (a : Instruction l site outer reserve I) {p x} (h : I p x) :
    RowSuffix l site outer (reserve+1+armedCount l.initial.external) p x := by
  rw [Nat.add_assoc]
  exact a.span.prepend ⟨h,rfl⟩ (Nat.add_le_add_left (a.kernel h).armedBound 1)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
