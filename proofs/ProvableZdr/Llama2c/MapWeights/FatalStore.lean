import ProvableZdr.Llama2c.MapWeights.FaultDecision

namespace ProvableZdr.Llama2c.MapWeights.FaultExit
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c
open Composition Concrete CallLegs Llama2c.Main.Exit

private def live (l : Launch) (s : KernelState) (n : Nat) :=
  stageLive l s n ∨ ∃ x : State Img.image, x.machine = s ∧ StoreState l x ∧ 5 ≤ n

private def faultInvariant (l : Launch) (stop : KernelState → Prop) : ExpiryInvariant l stop where
  live := live l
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

private theorem storeSite {l x} (h : StoreState l x) : SiteState l x.machine := by
  obtain ⟨t,run,cert⟩ := h.cursor
  have ordinary := mapperPCOrdinary h.agree run cert.name
  simp only [Llama2c.Main.BuildTokenizerSampler.MallocReach.ordinaryPC,Bool.and_eq_true,bne_iff_ne] at ordinary
  exact SiteState.ofPC x.machine.RIP rfl ⟨ordinary.1.1.1,ordinary.1.1.2,ordinary.2⟩

/-- The ordinary rank at a failing store covers the SIGSEGV and the four cleanup replies. -/
theorem storeRank {l : Launch} {x : State Img.image} (h : StoreState l x) (stop : KernelState → Prop) :
    ∃ I : ExpiryInvariant l stop, I.live x.machine 5 :=
  ⟨faultInvariant l stop,.inr ⟨x,rfl,h,Nat.le_refl _⟩⟩

/-- From the actual faulting cursor, the SIGSEGV trap and four cleanup replies
    cost five productive decisions, plus at most one decision per armed timer.
    Accepted schedules may leave the state unchanged. -/
theorem finishStore {l : Launch} {x : State Img.image} (h : StoreState l x) (stop : KernelState → Prop) :
    ToCut l stop x.machine (5 + armedCount x.machine.external) ∧ SiteTrace l x.machine := by
  have atStore : live l x.machine 5 := .inr ⟨x,rfl,h,Nat.le_refl _⟩
  refine ⟨ExpiryContinuation.toCut ⟨faultInvariant l stop,5,atStore,Nat.le_refl _⟩,?_⟩
  apply SiteTrace.ofExpiryInvariant (faultInvariant l (fun _ => False)) _ atStore
  rintro _ _ (stage | ⟨y,rfl,point,_⟩)
  · exact stageSite stage
  · exact storeSite point

end ProvableZdr.Llama2c.MapWeights.FaultExit
