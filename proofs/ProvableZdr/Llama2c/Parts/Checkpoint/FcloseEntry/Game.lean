import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointEntryStages

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Img
open Llama2c.ReadCheckpoint.CheckpointEntryStages

private abbrev Stop (l : Launch) := Here Concrete.carry l .weights
private noncomputable abbrev VMstep := (linuxUserVM image instrs.knows).step

/-- Classification of a decision while a productive reader step is due. -/
inductive GameMove (l : Launch) (S : State image → Prop) (b : Nat)
    (x : State image) (d : Decision) : Prop where
  | reject (go : Engine.step P x.machine d = .reject)
  | schedule (eq : ∃ tid, d = .schedule tid) (go : VMstep x d = .next x [])
  | progress {y} (ordinary : ¬ External d) (accepted : RejectExternal d = false) (go : VMstep x d = .next y [])
      (obs : Observed l x.machine d) (count : armedCount y.machine.external ≤ armedCount x.machine.external)
      (game : ReaderGame l b y)
  | trigger {f a y} (eq : d = .trigger f a) (go : VMstep x d = .next y []) (held : S y)

structure GameTurn (l : Launch) (S : State image → Prop) (b : Nat) : Prop where
  facts : ∀ {x}, S x → StateFacts x.machine l.tid
  safe : ∀ {x}, S x → Spec.Llama2c.Safe l.initial x.machine l.tid l.ports
  pipes : ∀ {x}, S x → PipeRow l x.machine
  advance : ∀ {x}, S x → Composition.Advance x.machine
  timers : ∀ {x}, S x → armedCount x.machine.external ≤ armedCount l.initial.external
  move : ∀ {x}, S x → ∀ d, NoOutsidePipeActions d → GameMove l S b x d

variable {l : Launch} {S : State image → Prop} {b : Nat}

private def turnInvariant (turn : GameTurn l S b) : ExpiryInvariant l (Stop l) where
  live s n := (∃ I : ExpiryInvariant l (Stop l), I.live s n) ∨
    ∃ x : State image, x.machine = s ∧ n = b + 1 ∧ S x
  facts := by
    rintro _ _ (⟨I,h⟩ | ⟨x,rfl,rfl,h⟩) before
    · exact I.facts h before
    · exact turn.facts h
  turn := by
    rintro _ _ (⟨I, h⟩ | ⟨x, rfl, rfl, h⟩)
    · rcases I.turn h with done_ | ⟨safe, adv, next⟩
      · exact .inl done_
      refine .inr ⟨safe, adv, fun d plain passive => ?_⟩
      have go := next d plain passive
      by_cases ext : RejectExternal d = true
      · simpa only [ite_eq_left ext] using next d plain passive
      rw [ite_eq_right ext] at go ⊢
      exact go.extend (extra := 0) (fun _ _ h => .inl ⟨I, h⟩)
    refine .inr ⟨turn.safe h, turn.advance h, fun d plain passive => ?_⟩
    cases turn.move h d passive with
    | reject rej => split <;> simp [Composition.Step, rej]
    | schedule eq go =>
      obtain ⟨_, rfl⟩ := eq
      simp only [RejectExternal, Bool.false_eq_true, ite_false, Composition.Step, (step_next go).1,
        Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none]
      exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt], .inl trivial, b + 1,
        .inr ⟨_, rfl, rfl, h⟩, by simp [Ladder.productive]⟩
    | progress _ ordinary go obs _ game =>
      simp only [ordinary, Bool.false_eq_true, ite_false, Composition.Step, (step_next go).1,
        Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none]
      obtain ⟨I, n, live, cap⟩ := game.2.2
      exact ⟨obs.1, obs.2, .inl trivial, n, .inl ⟨I, live⟩, by
        have hp : Ladder.productive [d] ≤ 1 := by cases d <;> simp [Ladder.productive]
        omega⟩
    | trigger eq _ _ => exact (plain _ _ eq).elim
  count := by
    rintro _ _ d y es (⟨I, live⟩ | ⟨x, rfl, rfl, h⟩) plain accepted
    · exact I.count live plain accepted
    cases turn.move h d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next accepted) with
    | reject rej => rw [rej] at accepted; contradiction
    | schedule _ go => rw [(step_next go).1] at accepted; cases accepted; exact Nat.le_refl _
    | progress _ _ go _ count _ => rw [(step_next go).1] at accepted; cases accepted; exact count
    | trigger eq _ _ => exact (plain _ _ eq).elim
  expiry := by
    rintro _ _ f a y (⟨I, live⟩ | ⟨x, rfl, rfl, h⟩) accepted
    · exact .inl ⟨I, I.expiry live accepted⟩
    cases turn.move h (.trigger f a) trivial with
    | reject rej => rw [rej] at accepted; contradiction
    | schedule eq _ => obtain ⟨_, eq⟩ := eq; contradiction
    | progress plain _ _ _ _ _ => exact (plain trivial).elim
    | trigger _ go held =>
      rw [(step_next go).1] at accepted
      cases accepted
      exact .inr ⟨_, rfl, rfl, held⟩

private theorem turnContinuation (turn : GameTurn l S b) {x} (h : S x) :
    ExpiryContinuation l (Stop l) x.machine ((b + 1) + armedCount x.machine.external) :=
  ⟨turnInvariant turn, b + 1, .inr ⟨x, rfl, rfl, h⟩, Nat.le_refl _⟩

private def turnFrame (turn : GameTurn l S b) : CallerFrame l instrs (Stop l) where
  holds x := S x ∨ ∃ F : CallerFrame l instrs (Stop l),
    F.holds x ∧ F.expiryBudget ≤ b + armedCount l.initial.external
  safe := by
    rintro x (h | ⟨F, h, _⟩)
    · exact turn.safe h
    · exact F.safe h
  keepWithPipe := by
    rintro x y d (h | ⟨F, h, room⟩) before go eff
    · cases turn.move h d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next (step_next go).1) with
      | reject rej => rw [vm_reject rej] at go; cases go
      | schedule _ step => cases go.symm.trans step; exact .inl h
      | progress _ _ step _ _ game => cases go.symm.trans step; exact .inr game.1
      | trigger _ step held => cases go.symm.trans step; exact .inl held
    · exact .inr ⟨F, F.keepWithPipe h before go eff, room⟩
  pipes := by
    rintro x (h | ⟨F, h, _⟩) before
    · exact turn.pipes h
    · exact F.pipes h before
  observeOther := by
    rintro x y d (h | ⟨F, h, _⟩) before other go
    · cases turn.move h d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next (step_next go).1) with
      | reject rej => rw [vm_reject rej] at go; cases go
      | progress _ _ _ obs _ _ => exact obs
      | schedule eq _ => obtain ⟨_, rfl⟩ := eq; exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩
      | trigger eq _ _ => subst d; exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩
    · exact F.observeOther h before other go
  reads := by
    rintro x (h | ⟨F,h,_⟩) before
    · exact (turn.facts h).reads
    · exact F.reads h before
  calls := by
    rintro x (h | ⟨F,h,_⟩) before
    · exact (turn.facts h).calls
    · exact F.calls h before
  expiryBudget := (b + 1) + armedCount l.initial.external
  quiet := by
    rintro x d (h | ⟨F, h, room⟩) ext
    · cases turn.move h d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact ext) with
      | reject rej => exact .inl rej
      | schedule eq _ => obtain ⟨_, rfl⟩ := eq; contradiction
      | progress plain _ _ _ _ _ => exact (plain ext).elim
      | trigger eq go held =>
        obtain ⟨I, n, live, cap⟩ := turnContinuation turn held
        exact .inr ⟨_, _, _, eq, go, I, n, live, Nat.le_trans cap (Nat.add_le_add_left (turn.timers held) _)⟩
    · rcases F.quiet h ext with rej | ⟨f, a, y, eq, go, I, n, live, cap⟩
      · exact .inl rej
      exact .inr ⟨f, a, y, eq, go, I, n, live, by omega⟩

theorem GameTurn.game (turn : GameTurn l S b) {x} (h : S x) : ReaderGame l (b + 1) x :=
  ⟨⟨turnFrame turn, .inl h, Nat.le_refl _⟩,
    (turnContinuation turn h).toCut.weaken (Nat.add_le_add_left (turn.timers h) _),
    turnContinuation turn h⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry
