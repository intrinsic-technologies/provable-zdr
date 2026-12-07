import ProvableZdr.Llama2c.Main.Cleanup.RowSuffixCore

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs

/-- The ordinary instructions or wrapper replies between two frees. The rank
    counts productive decisions until the next continuation. -/
structure ReleaseSpan (l : Launch) (site : Site) (outer : KernelState) (reserve : Nat)
    (I : List Decision → State Img.image → Nat → Prop) : Prop where
  state : ∀ {p x n}, I p x n → atPrefix l p=x.machine
  sites : ∀ {p x n}, I p x n → SiteFacts l p
  safe : ∀ {p x n}, I p x n → Safe l.initial x.machine l.tid l.ports
  facts : ∀ {p x n}, I p x n → StateFacts x.machine l.tid
  pipe : ∀ {p x n}, I p x n → PipeFrame l x.machine
  quiet : ∀ {p x n e}, I p x n → ¬PendingPipe l x.machine e
  advance : ∀ {p x n}, I p x n → Advance x.machine
  ordinary : ∀ {p x n}, I p x n → ∀ d, NoOutsidePipeActions d → ¬External d → Engine.step P x.machine d=.reject ∨
    ∃ y, (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧ Observed l x.machine d ∧
      armedCount y.machine.external≤armedCount x.machine.external ∧
      ((∃ j, I (p++[d]) y j ∧ j+Ladder.productive [d]≤n) ∨
        (RowSuffix l site outer reserve (p++[d]) y ∧ Ladder.productive [d]≤n))
  environment : ∀ {p x n d}, I p x n → External d → Engine.step P x.machine d=.reject ∨
    ∃ f a y, d=.trigger f a ∧ (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧
      I (p++[d]) y n ∧ armedCount y.machine.external<armedCount x.machine.external

namespace ReleaseSpan
variable {l site outer reserve I} (span : ReleaseSpan l site outer reserve I)

private abbrev Live (s : KernelState) (n : Nat) : Prop :=
  (∃ rest : ExpiryInvariant l (RowStop l site outer), rest.live s n) ∨
  ∃ p x j, n=reserve+j ∧ x.machine=s ∧ I p x j

private def invariant : ExpiryInvariant l (RowStop l site outer) where
  live := Live (I:=I) (reserve:=reserve)
  facts := by
    rintro _ _ (⟨rest,live⟩|⟨_,_,_,rfl,rfl,held⟩) before
    · exact rest.facts live before
    · exact span.facts held
  turn := by
    rintro s n (⟨rest,done_⟩|⟨p,x,j,rfl,rfl,h⟩)
    · rcases rest.turn done_ with stop|⟨safe,adv,move⟩
      · exact .inl stop
      refine .inr ⟨safe,adv,fun d plain passive => ?_⟩
      by_cases ext : RejectExternal d=true
      · simpa only [ite_eq_left ext] using move d plain passive
      have step := move d plain passive
      rw [ite_eq_right ext] at step ⊢
      exact step.extend (extra:=0) (fun _ _ h => .inl ⟨rest,h⟩)
    refine .inr ⟨span.safe h,span.advance h,fun d plain passive => ?_⟩
    by_cases ext : RejectExternal d=true
    · rw [ite_eq_left ext]
      have env : External d := by cases d <;> first | trivial | contradiction
      rcases span.environment h env with rej|⟨f,a,_,rfl,_⟩
      · exact rej
      · exact (plain f a rfl).elim
    rw [ite_eq_right ext]
    have regular : ¬External d := by
      cases d <;> try exact id
      case trigger f a => exact (plain f a rfl).elim
      all_goals contradiction
    rcases span.ordinary h d passive regular with rej|⟨y,go,obs,_,more⟩
    · simp [Step,rej]
    simp only [Step,(step_next go).1,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,Bool.false_eq_true,ite_false]
    rcases more with ⟨k,held,cost⟩|⟨suffix,cost⟩
    · exact ⟨obs.1,obs.2,.inl trivial,reserve+k,.inr ⟨_,y,k,rfl,rfl,held⟩,by omega⟩
    · obtain ⟨rest,k,done_,cap⟩ := suffix.expiry
      exact ⟨obs.1,obs.2,.inl trivial,k,.inl ⟨rest,done_⟩,by omega⟩
  count := by
    rintro s n d z es (⟨rest,done_⟩|⟨p,x,j,rfl,rfl,h⟩) plain next
    · exact rest.count done_ plain next
    by_cases ext : External d
    · rcases span.environment h ext with rej|⟨f,a,_,rfl,_⟩
      · rw [rej] at next; contradiction
      · exact (plain f a rfl).elim
    have passive : NoOutsidePipeActions d :=
      noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next next
    rcases span.ordinary h d passive ext with rej|⟨y,go,_,count,_⟩
    · rw [rej] at next; contradiction
    rw [(step_next go).1] at next
    cases next; exact count
  expiry := by
    rintro s n f a z (⟨rest,done_⟩|⟨p,x,j,rfl,rfl,h⟩) next
    · exact .inl ⟨rest,rest.expiry done_ next⟩
    rcases span.environment (d:=.trigger f a) h trivial with rej|⟨_,_,y,_,go,held,_⟩
    · rw [rej] at next; contradiction
    rw [(step_next go).1] at next
    cases next; exact .inr ⟨_,y,_,rfl,rfl,held⟩

include span in
private theorem next {p x n} (h : I p x n) (d : Decision) (passive : NoOutsidePipeActions d) :
    Engine.step P x.machine d=.reject ∨ ∃ y, (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧
      Observed l x.machine d ∧ ((∃ j, I (p++[d]) y j ∧ j+armedCount y.machine.external≤n+armedCount x.machine.external) ∨
      RowSuffix l site outer reserve (p++[d]) y) := by
  by_cases ext : External d
  · rcases span.environment h ext with rej|⟨f,a,y,rfl,go,held,spent⟩
    · exact .inl rej
    exact .inr ⟨y,go,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,.inl ⟨n,held,by omega⟩⟩
  rcases span.ordinary h d passive ext with rej|⟨y,go,obs,count,more⟩
  · exact .inl rej
  refine .inr ⟨y,go,obs,?_⟩
  rcases more with ⟨j,held,cost⟩|⟨suffix,_⟩
  · exact .inl ⟨j,held,by omega⟩
  · exact .inr suffix

include span in
private theorem cover {p x n} (h : I p x n) : SitesFrom l site.back p := by
  intro turns
  induction turns generalizing p x n with
  | nil => exact fun _ => .inl (by simpa using span.sites h)
  | cons d turns ih =>
    intro exhausted
    rcases span.next h d (passive_of_exhausted P _ _ exhausted d (by simp)) with rejected|⟨y,go,_,more⟩
    · obtain ⟨_,_,accepted,_⟩ := prefixSuccessor exhausted
      rw [span.state h,rejected] at accepted; cases accepted
    have restEx : (Ladder.trace P l.initial ((p++[d])++turns)).ending=.exhausted := by
      simpa only [List.append_assoc,List.singleton_append] using exhausted
    have rest : SiteFacts l ((p++[d])++turns) ∨ ∃ front rest, turns=front++rest ∧ SiteBoundary l site.back ((p++[d])++front) := by
      rcases more with ⟨j,held,_⟩|suffix
      · exact ih held restEx
      · exact suffix.sites turns restEx
    rcases rest with facts|⟨front,rest,rfl,boundary⟩
    · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using facts)
    · exact .inr ⟨d::front,rest,rfl,by simpa only [List.append_assoc,List.singleton_append] using boundary⟩

private abbrev Held (cap : Nat) (z : State Img.image) : Prop :=
  (∃ q n, I q z n ∧ n+armedCount z.machine.external≤cap) ∨ WalkAt l site outer reserve z

private def walk (cap : Nat) : RowWalk l site outer Img.instrs (fun _ x => Held (l:=l) (site:=site) (outer:=outer) (I:=I) (reserve:=reserve) cap x) where
  safe := fun h => h.elim (fun ⟨_,_,held,_⟩ => span.safe held) (fun rest => WalkAt.walk.safe (p:=[]) rest)
  pipe := fun h => h.elim (fun ⟨_,_,held,_⟩ => span.pipe held) (fun rest => WalkAt.walk.pipe (p:=[]) rest)
  request := fun h early ask => h.elim (fun ⟨_,_,held,_⟩ => (span.quiet held ask).elim)
    (fun rest => WalkAt.walk.request (p:=[]) rest early ask)
  step := by
    rintro p x y d (⟨q,n,h,bound⟩|rest) early go effects
    · rcases span.next h d (noOutsidePipeActions_of_ne fun _ hid => by
          subst hid; exact engine_externalPipeEnd_ne_next (step_next go).1) with rejected|⟨_,move,_,more⟩
      · rw [vm_reject rejected] at go; contradiction
      rw [go] at move; cases move
      exact more.elim (fun ⟨j,held,cost⟩ => .inl ⟨_,j,held,Nat.le_trans cost bound⟩) (fun k => .inr k.walk)
    · exact .inr (WalkAt.walk.step (p:=[]) rest early go effects)
  observe := by
    rintro p x y d (⟨q,n,h,bound⟩|rest) early plain go
    · rcases span.next h d (noOutsidePipeActions_of_ne fun _ hid => by
          subst hid; exact engine_externalPipeEnd_ne_next (step_next go).1) with rejected|⟨_,_,obs,_⟩
      · rw [vm_reject rejected] at go; contradiction
      · exact obs
    · exact WalkAt.walk.observe (p:=[]) rest early plain go
  budget := reserve+cap
  reads := fun h early => h.elim (fun ⟨_,_,held,_⟩ => (span.facts held).reads)
    (fun rest => WalkAt.walk.reads (p:=[]) rest early)
  calls := fun h early => h.elim (fun ⟨_,_,held,_⟩ => (span.facts held).calls)
    (fun rest => WalkAt.walk.calls (p:=[]) rest early)
  externalStep := by
    rintro p x d (⟨q,n,h,bound⟩|rest) ext
    · rcases span.environment h ext with reject|⟨f,a,y,rfl,go,held,spent⟩
      · exact .inl reject
      exact .inr ⟨f,a,y,rfl,go,span.invariant,reserve+n,.inr ⟨_,y,_,rfl,rfl,held⟩,by omega⟩
    · rcases WalkAt.walk.externalStep (p:=[]) rest ext with rejected|⟨f,a,y,rfl,go,inv,k,live,room⟩
      · exact .inl rejected
      · exact .inr ⟨f,a,y,rfl,go,inv,k,live,Nat.le_trans room (Nat.le_add_right reserve cap)⟩

include span in
theorem prepend {p x n cap} (h : I p x n) (room : n+armedCount x.machine.external≤cap) :
    RowSuffix l site outer (reserve+cap) p x :=
  ⟨⟨_,span.walk cap,[],.inl ⟨p,n,h,room⟩,Nat.le_refl _⟩,
   ⟨span.invariant,reserve+n,.inr ⟨p,x,n,rfl,rfl,h⟩,by omega⟩,span.cover h⟩

end ReleaseSpan
end ProvableZdr.Llama2c.Main.Cleanup
