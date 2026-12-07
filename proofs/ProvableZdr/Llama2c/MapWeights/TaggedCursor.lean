import ProvableZdr.Llama2c.MapWeights.TaggedRank

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Img

namespace RankCursor
variable {l : Launch} {R : List Decision → State image → Prop} {stop : KernelState → Prop}
  {source target : Thread KernelData} {p : List Decision} {x : State image} (frame : RankFrame l R)

private abbrev LiveT (l : Launch) (R : List Decision → State image → Prop) (stop : KernelState → Prop)
    (source : Thread KernelData) (b : Nat) (s : KernelState) (n : Nat) : Prop :=
  (∃ I : TaggedInvariant l stop, I.live s n) ∨
    ∃ p x, x.machine = s ∧ n = b+1 ∧ RankCursor l R source p x

private def taggedInvariant {b} (phys : ∀ {p x t}, R p x → Running x l.tid t → RowPhys l x.machine)
    (fn : source.fn = "memory_map_weights") (step : source.step image = .next target)
    (finish : ∀ {p x}, RankCursor l R target p x → TaggedRank l stop x.machine b) :
    TaggedInvariant l stop where
  live := LiveT l R stop source b
  facts := by
    rintro _ _ (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩) before
    · exact rest.facts live before
    · obtain ⟨_,run,_⟩ := point.running
      exact StateFacts.of_running point.agrees run
  turn := by
    rintro _ _ (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩)
    · rcases rest.turn live with atEnd | ⟨safe,adv,next⟩
      · exact .inl atEnd
      refine .inr ⟨safe,adv,fun d plain passive => ?_⟩
      by_cases ext : RejectExternal d = true
      · simpa only [ite_eq_left ext] using next d plain passive
      have go := next d plain passive
      rw [ite_eq_right ext] at go ⊢
      exact go.extend (extra:=0) (fun _ _ h => .inl ⟨rest,h⟩)
    refine .inr ⟨frame.safe point.held,point.productive fn step,fun d plain passive => ?_⟩
    cases point.move frame fn step d passive with
    | reject rej => split <;> simp [Step,rej]
    | schedule eq go held =>
      subst d
      simp only [RejectExternal,Bool.false_eq_true,ite_false,Step,(step_next go).1,
        Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none]
      exact ⟨by simp [Composition.callAt],by simp [Composition.decodeAt],.inl trivial,b+1,
        .inr ⟨_,_,rfl,rfl,held⟩,by simp [Ladder.productive]⟩
    | run eq go obs _ held =>
      subst d
      simp only [RejectExternal,Bool.false_eq_true,ite_false,Step,(step_next go).1,
        Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none]
      obtain ⟨I,n,live,cap⟩ := finish held
      exact ⟨obs.1,obs.2,.inl trivial,n,.inl ⟨I,live⟩,by change n+1 ≤ b+1; omega⟩
    | trigger eq _ _ => exact (plain _ _ eq).elim
  count := by
    rintro _ _ d y es (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩) plain accepted
    · exact rest.count live plain accepted
    have passive : NoOutsidePipeActions d := by
      cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next accepted).elim
    cases point.move frame fn step d passive with
    | reject rej => rw [rej] at accepted; contradiction
    | schedule _ go _ => rw [(step_next go).1] at accepted; cases accepted; exact Nat.le_refl _
    | run _ go _ count _ => rw [(step_next go).1] at accepted; cases accepted; exact Nat.le_of_eq count
    | trigger eq _ _ => exact (plain _ _ eq).elim
  expiry := by
    rintro _ _ f a y (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩) accepted
    · exact .inl ⟨rest,rest.expiry live accepted⟩
    cases point.move frame fn step (.trigger f a) trivial with
    | reject rej => rw [rej] at accepted; contradiction
    | schedule eq _ _ | run eq _ _ _ _ => contradiction
    | trigger _ go held =>
      rw [(step_next go).1] at accepted
      cases accepted
      exact .inr ⟨_,_,rfl,rfl,held⟩
  closed := by
    rintro _ _ d y (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩) here before accepted
    · exact rest.closed live here before accepted
    have passive : NoOutsidePipeActions d := by
      cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next accepted).elim
    cases point.move frame fn step d passive with
    | reject rej => rw [rej] at accepted; contradiction
    | schedule _ go _ => rw [(step_next go).1] at accepted; cases accepted; exact here
    | run _ go _ _ held =>
      rw [(step_next go).1] at accepted; cases accepted
      obtain ⟨_,run,_⟩ := held.running
      exact phys held.held run
    | trigger _ go held =>
      rw [(step_next go).1] at accepted; cases accepted
      obtain ⟨_,run,_⟩ := held.running
      exact phys held.held run

include frame in
/-- `prependRank` with an invariant that keeps the physical row facts. -/
theorem prependTagged {b n first last}
    (phys : ∀ {p x t}, R p x → Running x l.tid t → RowPhys l x.machine)
    (path : MapperSteps n first last)
    (finish : ∀ {p x}, RankCursor l R last p x → TaggedRank l stop x.machine b)
    (point : RankCursor l R first p x) : TaggedRank l stop x.machine (b+n) := by
  obtain ⟨k,cap,steps,names⟩ := path
  suffices ranked : TaggedRank l stop x.machine (b+k) from ranked.weaken (by omega)
  clear cap
  induction steps generalizing p x with
  | zero => exact finish point
  | @succ k t u v edge rest ih =>
    have fn := names (.zero _) (Nat.zero_lt_succ _)
    have next {q y} (h : RankCursor l R u q y) : TaggedRank l stop y.machine (b+k) := by
      apply ih <;> first | exact finish | exact h | exact fun pre lt => names (.succ edge pre) (Nat.succ_lt_succ lt)
    exact ⟨taggedInvariant frame phys fn edge next,b+k+1,.inr ⟨p,x,rfl,rfl,point⟩,by omega⟩

end RankCursor
end ProvableZdr.Llama2c.MapWeights
