import ProvableZdr.Llama2c.MapWeights.FatalStore
import ProvableZdr.Llama2c.MapWeights.TaggedRank

namespace ProvableZdr.Llama2c.MapWeights.FaultExit
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c
open Composition Concrete CallLegs Llama2c.Main.Exit

/-- The faulting store emits its trap with the step that takes it. -/
theorem StoreState.noQuietRun {l : Launch} {x y : State Img.image} {i : StepInputs} (h : StoreState l x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) : False := by
  obtain ⟨u,run,cert⟩ := h.cursor
  obtain ⟨f⟩ := cert.cert (.start _)
  have memory := (h.agree.running run).1
  have single := memory ▸ f.alone
  obtain ⟨task,found,user⟩ := run.user
  obtain rfl := Option.some.inj (found.symm.trans single.found)
  have quiet := (h.quiet _ _ single.found).signals
  by_cases clear : f.task.clearChildTid = 0
  · obtain ⟨_,go',_,_⟩ := immediateStore h.agree run f h.safe user quiet clear i
    cases go.symm.trans go'
  · obtain ⟨_,go',_⟩ := f.staged h.agree run clear i
    cases go.symm.trans go'

/-- A staged exit is not a physical row state. -/
theorem stageLive.notRow {l : Launch} {s : KernelState} {n : Nat} (h : stageLive l s n)
    (phys : RowPhys l s) : False := by
  obtain ⟨x,_,_,_,_,_,rfl,_,_,killed,_⟩ := h
  obtain ⟨_,found,phase,_⟩ := killed.staged.kernel.task
  obtain ⟨t,hit,active⟩ := phys.active
  cases Option.some.inj (found.symm.trans hit)
  rcases active with user | ⟨e,sys⟩
  · rw [phase] at user; cases user
  · rw [phase] at sys; cases sys

private def liveT (l : Launch) (s : KernelState) (n : Nat) :=
  stageLive l s n ∨ ∃ x : State Img.image, x.machine = s ∧ StoreState l x ∧ 5 ≤ n

/-- `faultInvariant` with the physical row closure. -/
def taggedFaultInvariant (l : Launch) (stop : KernelState → Prop) : TaggedInvariant l stop where
  live := liveT l
  facts := by
    rintro _ _ (stage | ⟨x,rfl,h,_⟩) before
    · exact (stagedInvariant l stop).facts stage before
    · obtain ⟨_,run,_⟩ := h.cursor
      exact StateFacts.of_running h.agree run
  turn := by
    rintro s n (stage | ⟨x,rfl,h,room⟩)
    · rcases (stagedInvariant l stop).turn stage with done_ | ⟨safe,advance,each⟩
      · exact .inl done_
      · refine .inr ⟨safe,advance,fun d env passive => ?_⟩
        have step := each d env passive
        by_cases external : RejectExternal d = true
        · simpa only [external,ite_true] using step
        · simp only [external,Bool.false_eq_true,ite_false] at step ⊢
          exact step.extend (extra:=0) (fun _ _ hs => .inl hs)
    · refine .inr ⟨h.safe,h.advance,fun d env passive => ?_⟩
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i,rfl⟩ := run
        have obs := h.observed i
        cases h.run i with
        | exited go done_ events safe _ gone =>
          simp only [RejectExternal,Bool.false_eq_true,ite_false,Composition.Step,(step_next go).1,done_,ite_true]
          exact ⟨obs.1,obs.2,events,safe,Composition.PendingCallAllowed.of_absent (gone _)⟩
        | staged go valid traps stage _ =>
          simp only [RejectExternal,Bool.false_eq_true,ite_false,Composition.Step,(step_next go).1,valid]
          exact ⟨obs.1,obs.2,.inr traps,4,.inl stage,by change 5 ≤ n; exact room⟩
      · rcases h.other env (fun i eq => run ⟨i,eq⟩) passive with reject | ⟨t,rfl,idle⟩
        · split <;> simp only [Composition.Step,reject]
        · simp only [RejectExternal,Bool.false_eq_true,ite_false,Composition.Step,idle,Ladder.exitStatus?,
            List.findSome?_nil,Option.isSome_none]
          exact ⟨by simp [Composition.callAt],by simp [Composition.decodeAt],.inl trivial,n,
            .inr ⟨x,rfl,h,room⟩,by simp [Ladder.productive]⟩
  count := by
    rintro s n d t es (stage | ⟨x,rfl,h,_⟩) env next
    · exact (stagedInvariant l stop).count stage env next
    · by_cases run : ∃ i, d = .run i
      · obtain ⟨i,rfl⟩ := run
        cases h.run i with
        | exited go _ _ _ count | staged go _ _ _ count =>
          rw [(step_next go).1] at next; cases next; exact Nat.le_of_eq count
      · rcases h.other env (fun i eq => run ⟨i,eq⟩) (passive_of_next next) with reject | ⟨_,rfl,idle⟩
        · rw [reject] at next; cases next
        · rw [idle] at next; cases next; exact Nat.le_refl _
  expiry := by
    rintro s n file answers t (stage | ⟨x,rfl,h,room⟩) next
    · exact .inl ((stagedInvariant l stop).expiry stage next)
    · obtain ⟨y,eq,point⟩ := h.expiry next
      exact .inr ⟨y,eq,point,room⟩
  closed := by
    rintro s n d s' (stage | ⟨x,rfl,h,_⟩) phys _ accepted
    · exact (stage.notRow phys).elim
    by_cases run : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := run
      cases h.run i with
      | exited go done_ _ _ _ =>
        rw [(step_next go).1] at accepted
        injection accepted with _ none_
        subst none_
        simp [Ladder.exitStatus?] at done_
      | staged go _ _ _ _ =>
        rw [(step_next go).1] at accepted
        injection accepted with _ none_
        subst none_
        exact (h.noQuietRun go).elim
    by_cases trig : ∃ f a, d = .trigger f a
    · obtain ⟨f,a,rfl⟩ := trig
      exact phys.afterTrigger accepted
    rcases h.other (fun f a e => trig ⟨f,a,e⟩) (fun i e => run ⟨i,e⟩) (passive_of_next accepted) with
      reject | ⟨_,rfl,idle⟩
    · rw [reject] at accepted; cases accepted
    · rw [idle] at accepted; cases accepted; exact phys

/-- `storeRank` with the physical row closure. -/
theorem storeTagged {l : Launch} {x : State Img.image} (h : StoreState l x) (stop : KernelState → Prop) :
    ∃ I : TaggedInvariant l stop, I.live x.machine 5 :=
  ⟨taggedFaultInvariant l stop,.inr ⟨x,rfl,h,Nat.le_refl _⟩⟩

end ProvableZdr.Llama2c.MapWeights.FaultExit
