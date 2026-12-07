import ProvableZdr.Llama2c.MapWeights.PhysicalRank
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs

/-- The kernel facts a weights caller frame keeps at every state of the mapper
    walk where the launched task is in user mode or in a pending call. A staged
    exit is excluded by its phase. -/
structure RowPhys (l : Launch) (s : KernelState) : Prop where
  safe : Spec.Llama2c.Safe l.initial s l.tid l.ports
  pipe : PipeFrame l s
  noPendingPipe : ∀ e, ¬PendingPipe l s e
  sockets : ∀ id, s.external.socket? id = none
  zombies : NoExternalZombie s.external
  active : ∃ t, s.external.task? l.tid = some t ∧ (t.phase = .user ∨ ∃ e, t.phase = .syscall e)

theorem MapperPhysical.rowPhys {l : Launch} {s : KernelState} (h : MapperPhysical l s)
    (user : ∃ t, s.external.task? l.tid = some t ∧ t.phase = .user) : RowPhys l s :=
  ⟨h.memory.safe,h.memory.pipe,h.noPendingPipe,h.fault.sockets,h.zombies,
    by obtain ⟨t,found,phase⟩ := user; exact ⟨t,found,.inl phase⟩⟩

/-- An accepted timer expiry keeps the physical row facts. -/
theorem RowPhys.afterTrigger {l : Launch} {s s' : KernelState} {f a} (h : RowPhys l s)
    (go : LinuxUser.Engine.step P s (.trigger f a) = .next s' []) : RowPhys l s' := by
  rcases engine_trigger_every P s f a with rej | ⟨_,st,dl,tm,found,kind,_,fired,_⟩
  · rw [rej] at go; cases go
  rw [go] at fired
  injection fired with same
  subst same
  obtain ⟨t,task,phase⟩ := h.active
  exact ⟨Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry dl tm h.safe found kind,
    Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.pipe found kind,
    fun e pending => h.noPendingPipe e pending,fun id => h.sockets id,
    h.zombies.expiredKernel f st dl tm,⟨t,task,phase⟩⟩

/-- An expiry invariant whose accepted event-free steps keep `RowPhys` from a
    live state before the cut. -/
structure TaggedInvariant (l : Launch) (stop : KernelState → Prop) extends ExpiryInvariant l stop where
  closed : ∀ {s n d s'}, live s n → RowPhys l s → ¬ stop s →
    LinuxUser.Engine.step P s d = .next s' [] → RowPhys l s'

/-- An ordinary rank whose invariant also keeps the physical caller facts. -/
def TaggedRank (l : Launch) (stop : KernelState → Prop) (s : KernelState) (budget : Nat) : Prop :=
  ∃ (I : TaggedInvariant l stop) (n : Nat), I.live s n ∧ n ≤ budget

namespace TaggedRank
variable {l : Launch} {stop : KernelState → Prop} {s : KernelState} {b : Nat}

theorem mapper (h : TaggedRank l stop s b) : MapperRank l stop s b := by
  obtain ⟨I,n,live,cap⟩ := h
  exact ⟨I.toExpiryInvariant,n,live,cap⟩

theorem weaken {c} (h : TaggedRank l stop s b) (le : b ≤ c) : TaggedRank l stop s c := by
  obtain ⟨I,n,live,cap⟩ := h
  exact ⟨I,n,live,Nat.le_trans cap le⟩

theorem continuation (h : TaggedRank l stop s b) :
    ExpiryContinuation l stop s (b + armedCount s.external) :=
  h.mapper.continuation

end TaggedRank

variable {img : Image KernelData}

/-- The caller frame of a tagged rank. Observations and the successor rank
    come from the invariant's own turn. The pipe row is the physical frame with
    no pending pipe call. -/
def taggedFrame (l : Launch) (G : Image.Instrs engineMachine img) (stop : KernelState → Prop)
    (budget : Nat) : CallerFrame l G stop where
  holds x := Agrees G.lifting x ∧ RowPhys l x.machine ∧
    ∃ (J : TaggedInvariant l stop) (n : Nat), J.live x.machine n ∧ n + armedCount x.machine.external ≤ budget
  safe h := h.2.1.safe
  keepWithPipe := by
    rintro x y d ⟨ag,phys,J,n,live,bound⟩ before go _
    have eng := (step_next go).1
    refine ⟨ag.of_step G.runRule go,J.closed live phys before eng,?_⟩
    by_cases trig : ∃ f a, d = .trigger f a
    · obtain ⟨f,a,rfl⟩ := trig
      rcases engine_trigger_every P x.machine f a with rej | ⟨_,_,_,_,_,_,_,fired,spent⟩
      · rw [rej] at eng; cases eng
      rw [eng] at fired
      injection fired with same
      have used : armedCount y.machine.external + 1 = armedCount x.machine.external := by
        rw [same]; exact spent
      exact ⟨J,n,J.expiry live eng,by omega⟩
    · have ordinary : ∀ f a, d ≠ .trigger f a := fun f a e => trig ⟨f,a,e⟩
      rcases J.turn live with done_ | ⟨_,_,next⟩
      · exact (before done_).elim
      have st := next d ordinary
        (by cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next eng).elim)
      split at st
      · rw [eng] at st; cases st
      · simp only [Step,eng,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,Bool.false_eq_true,
          ite_false] at st
        obtain ⟨j,nextLive,cost⟩ := st.2.2.2
        have count := J.count live ordinary eng
        exact ⟨J,j,nextLive,by omega⟩
  pipes := fun h _ => ⟨h.2.1.pipe,fun e pending => (h.2.1.noPendingPipe e pending).elim⟩
  observeOther := by
    rintro x y d ⟨_,_,J,n,live,_⟩ before _ go
    have eng := (step_next go).1
    by_cases trig : ∃ f a, d = .trigger f a
    · obtain ⟨f,a,rfl⟩ := trig
      exact ⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩
    rcases J.turn live with done_ | ⟨_,_,next⟩
    · exact (before done_).elim
    have st := next d (fun f a e => trig ⟨f,a,e⟩)
      (by cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next eng).elim)
    split at st
    · rw [eng] at st; cases st
    · simp only [Step,eng] at st
      exact ⟨st.1,st.2.1⟩
  expiryBudget := budget
  quiet := by
    rintro x d ⟨ag,phys,J,n,live,bound⟩ ext
    cases d with
    | network id ev => exact .inl (engine_network_absent id ev (phys.sockets id))
    | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid phys.zombies)
    | trigger file answers =>
      rcases ag.trigger_every file answers with rej | ⟨_,_,_,_,_,_,_,fired,spent⟩
      · exact .inl (step_reject.mp rej)
      exact .inr ⟨file,answers,_,rfl,fired,
        ⟨J.toExpiryInvariant,n,J.expiry live (step_next fired).1,by omega⟩⟩
    | schedule _ | run _ | reply _ | resume _ _ | externalPipeEnd _ => exact ext.elim
  reads := fun ⟨_,_,J,_,live,_⟩ before => (J.facts live before).reads
  calls := fun ⟨_,_,J,_,live,_⟩ before => (J.facts live before).calls

theorem taggedFrame.held {l : Launch} {G : Image.Instrs engineMachine img} {stop : KernelState → Prop}
    {b : Nat} {x : State img} (ag : Agrees G.lifting x) (phys : RowPhys l x.machine)
    (rank : TaggedRank l stop x.machine b) :
    (taggedFrame l G stop (b + armedCount x.machine.external)).holds x := by
  obtain ⟨J,n,live,cap⟩ := rank
  exact ⟨ag,phys,J,n,live,Nat.add_le_add_right cap _⟩

end ProvableZdr.Llama2c.MapWeights
