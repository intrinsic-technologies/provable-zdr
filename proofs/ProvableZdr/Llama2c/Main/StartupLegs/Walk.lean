import ProvableZdr.Llama2c.Main.BuildTransformer.Interval
import ProvableZdr.Llama2c.CallLegs.Turn

namespace ProvableZdr.Llama2c.Composition.Startup

open LinuxUser Spec Concrete CallLegs

/-- A schedule extends the decision list without changing the physical state.
    An instruction, reply or timer expiry consumes part of the remaining rank. -/
def Motion (l : Launch) (I : List Decision → Nat → Prop) (ds : List Decision)
    (k : Nat) (d : Decision) : Prop :=
  let s := atPrefix l ds
  let after_ := ds ++ [d]
  Engine.step P s d = .reject ∨
    (∃ tid, d = .schedule tid ∧ Engine.step P s d = .next s [] ∧ I after_ (k+1)) ∨
    (Engine.step P s d = .next (atPrefix l after_) [] ∧ Observed l s d ∧ ∃ j ≤ k, I after_ j)

/-- A ranked walk hands off at the exact decision prefix for the destination
    cut. Intermediate prefixes discharge the startup site obligations. -/
def WalkUntil (l : Launch) (stop : List Decision → Prop) (I : List Decision → Nat → Prop) : Prop :=
  ∀ ds n, I ds n → stop ds ∨ ∃ k, n = k+1 ∧
    Llama2c.Safe l.initial (atPrefix l ds) l.tid l.ports ∧
    Advance (atPrefix l ds) ∧ StateFacts (atPrefix l ds) l.tid ∧ SiteFacts l ds ∧
    ∀ d, LinuxUserProofs.VM.NoOutsidePipeActions d → Motion l I ds k d

abbrev RankedWalk (l : Launch) (dest : Cut) := WalkUntil l (SiteBoundary l dest)

theorem RankedWalk.toCut {l b I} (walk : RankedWalk l b I) {ds n} (live : I ds n) :
    ToCut l (Here carry l b) (atPrefix l ds) n := by
  induction n using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    obtain arrived | ⟨k,rfl,safe,adv,ready,_,move⟩ := walk ds n live
    · exact .finish arrived.1
    apply ToCut.turn safe adv (facts := ready)
    intro d passive
    rcases move d passive with bad | ⟨tid,rfl,go,_⟩ | ⟨go,obs,j,le,next⟩
    · exact .inl (.inl bad)
    · exact .inl (.inr ⟨tid,rfl,go⟩)
    · exact .inr ⟨_,go,obs,(ih j (by omega) next).weaken le⟩

theorem RankedWalk.legAndInterval {l a b I} (walk : RankedWalk l b I) (diff : a.pc ≠ b.pc)
    (bound : Nat) (start : ∀ ds, SiteBoundary l a ds →
      (Ladder.trace P l.initial ds).ending = .exhausted → ∃ n ≤ bound, I ds n) :
    Leg carry l a b ∧ SiteInterval l a (some b) := by
  constructor
  · refine ⟨segmentOfToCut bound ?_⟩
    intro s here
    obtain ⟨ds,H,ex,eq,cut⟩ := here.2.1
    subst s
    obtain ⟨n,le,h⟩ := start ds ⟨here,H,cut⟩ ex
    exact (walk.toCut h).weaken le
  · let inside ds := (∃ n, I ds n) ∧ ¬SiteBoundary l b ds
    apply intervalOfSteps inside
    · intro ds here ex
      obtain ⟨n,_,h⟩ := start ds here ex
      exact ⟨⟨n,h⟩,fun end_ => diff (here.1.1.1.rip.symm.trans end_.1.1.1.rip)⟩
    · rintro ds ⟨⟨n,h⟩,before⟩
      rcases walk ds n h with stop | ⟨_,_,_,_,_,facts,_⟩
      · exact (before stop).elim
      · exact facts
    · rintro ds d t es ⟨⟨n,h⟩,before⟩ go _
      by_cases done_ : SiteBoundary l b (ds ++ [d])
      · exact .inr ⟨_,rfl,done_⟩
      · apply Or.inl
        refine ⟨?_,done_⟩
        rcases walk ds n h with stop | ⟨k,_,_,_,_,_,move⟩
        · exact (before stop).elim
        · have passive : LinuxUserProofs.VM.NoOutsidePipeActions d := noOutsidePipeActions_of_ne fun _ hid => by
            subst hid
            exact LinuxUserProofs.engine_externalPipeEnd_ne_next go
          rcases move d passive with rejected | ⟨_,_,_,next⟩ | ⟨_,_,j,_,next⟩
          · rw [go] at rejected
            cases rejected
          · exact ⟨_,next⟩
          · exact ⟨j,next⟩

end ProvableZdr.Llama2c.Composition.Startup
