import ProvableZdr.Llama2c.Main.StartupLegs.Walk

namespace ProvableZdr.Llama2c.Composition.Startup

open LinuxUser Spec Concrete

private theorem Motion.map {l ds k n d I J} (move : Motion l I ds k d)
    (schedule : I (ds++[d]) (k+1) → J (ds++[d]) (n+1))
    (smaller : ∀ j ≤ k, I (ds++[d]) j → ∃ i ≤ n, J (ds++[d]) i) : Motion l J ds n d := by
  rcases move with reject | ⟨tid,rfl,go,next⟩ | ⟨go,obs,j,le,next⟩
  · exact .inl reject
  · exact .inr (.inl ⟨_,rfl,go,schedule next⟩)
  · exact .inr (.inr ⟨go,obs,smaller j le next⟩)

/-- Before the handoff the rank includes the reserved suffix bound. The suffix
    receives the actual prefix and can spend fewer turns than reserved. -/
def Joined (I J : List Decision → Nat → Prop) (reserve : Nat) (ds : List Decision) (n : Nat) :=
  (∃ k, I ds k ∧ k+reserve = n) ∨ ∃ k ≤ n, J ds k

theorem WalkUntil.thenWalk {l stop next I J} (first : WalkUntil l stop I)
    (tail : WalkUntil l next J) (reserve : Nat)
    (start : ∀ ds, stop ds → ∃ k ≤ reserve, J ds k) :
    WalkUntil l next (Joined I J reserve) := by
  have suffix {ds n k} (room : k ≤ n) (live : J ds k) :
      next ds ∨ ∃ i, n = i+1 ∧ Llama2c.Safe l.initial (atPrefix l ds) l.tid l.ports ∧
        Advance (atPrefix l ds) ∧ StateFacts (atPrefix l ds) l.tid ∧ SiteFacts l ds ∧
          ∀ d, LinuxUserProofs.VM.NoOutsidePipeActions d → Motion l (Joined I J reserve) ds i d := by
    rcases tail ds k live with hit | ⟨i,rfl,safe,adv,ready,sites,step⟩
    · exact .inl hit
    · cases n with
      | zero => omega
      | succ n =>
        refine .inr ⟨n,rfl,safe,adv,ready,sites,fun d passive => (step d passive).map (fun h => .inr ⟨_,room,h⟩) ?_⟩
        intro j small h
        exact ⟨j,by omega,.inr ⟨j,Nat.le_refl _,h⟩⟩
  rintro ds n (⟨k,live,rfl⟩|⟨k,room,live⟩)
  · rcases first ds k live with hit | ⟨i,rfl,safe,adv,ready,sites,step⟩
    · obtain ⟨j,room,ready⟩ := start ds hit
      exact suffix (by omega) ready
    · refine .inr ⟨i+reserve,by omega,safe,adv,ready,sites,fun d passive => (step d passive).map ?_ ?_⟩
      · exact fun h => .inl ⟨i+1,h,by omega⟩
      · intro j small h
        exact ⟨j+reserve,by omega,.inl ⟨j,h,rfl⟩⟩
  · exact suffix room live

end ProvableZdr.Llama2c.Composition.Startup
