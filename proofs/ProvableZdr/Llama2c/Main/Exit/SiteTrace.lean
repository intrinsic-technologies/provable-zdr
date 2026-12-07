import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Llama2c.CallLegs.Turn

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition Composition.CallLegs

/-- The exit row cannot enter either allocator. A prefix still at libc exit
    must have the original exit words in its own selected address space. -/
structure SiteState (l : Launch) (s : KernelState) : Prop where
  malloc : ¬ AtPC l s 0x40639d
  calloc : ¬ AtPC l s 0x406040
  exit : AtPC l s 0x401040 → ExitReads s.external ∧
    memLoad s.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val ∧ ∃ sp, s.external.currentSpace? = some sp

namespace SiteState

theorem ofPC {l : Launch} {s : KernelState} (pc : BitVec 64)
    (at_ : (Machine.ThreadContext.capture s).RIP = pc)
    (outside : pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x401040) : SiteState l s :=
  ⟨fun h => outside.1 (at_.symm.trans h.rip), fun h => outside.2.1 (at_.symm.trans h.rip),
   fun h => (outside.2.2 (at_.symm.trans h.rip)).elim⟩

theorem ofKernel {l : Launch} {s : KernelState} {task : Task}
    (found : s.external.task? l.tid = some task) (kernel : task.phase ≠ .user) : SiteState l s := by
  have away {p} (at_ : AtPC l s p) : False := by
    obtain ⟨other,hit,user⟩ := at_.user
    cases Option.some.inj (found.symm.trans hit)
    exact kernel user
  exact ⟨away,away,fun h => (away h).elim⟩

theorem facts {l : Launch} {ds : List Decision} (h : SiteState l (Concrete.atPrefix l ds)) : SiteFacts l ds :=
  ⟨fun _ a which => which.elim (fun eq => (h.malloc (eq ▸ a)).elim) (fun eq => (h.calloc (eq ▸ a)).elim),h.exit⟩

end SiteState

/-- Every exhausted suffix of this physical state has the observations needed
    by the composition. An accepted exit event ends the trace before that suffix. -/
def SiteTrace (l : Launch) (s : KernelState) : Prop :=
  ∀ ds, (Ladder.trace P s ds).ending = .exhausted → SiteState l (Ladder.trace P s ds).state

/-- Carry the same physical prefix through the counted game and the site proof. -/
structure ExitPath (l : Launch) (s : KernelState) (n : Nat) : Prop where
  game : ToCut l (fun _ => False) s n
  sites : SiteTrace l s

theorem ExitPath.weaken {l s b n} (p : ExitPath l s b) (le : b ≤ n) : ExitPath l s n :=
  ⟨p.game.weaken le,p.sites⟩

theorem ExitPath.turn {l : Launch} {s : KernelState} {b : Nat} (site : SiteState l s)
    (facts : StateFacts s l.tid) (safe : Safe l.initial s l.tid l.ports) (advance : Composition.Advance s)
    (move : ∀ d, NoOutsidePipeActions d →
      Idle s d ∨ ∃ t, Engine.step P s d = .next t [] ∧ Observed l s d ∧ ExitPath l t b) :
    ExitPath l s (b+1) := by
  refine ⟨ToCut.turn safe advance (facts := facts) (fun d passive => (move d passive).imp_right ?_),?_⟩
  · rintro ⟨t,next,obs,p⟩
    exact ⟨t,next,obs,p.game⟩
  · intro ds
    induction ds with
    | nil => exact fun _ => site
    | cons d rest ih =>
      intro ex
      rcases move d (passive_of_exhausted P s _ ex d (by simp)) with (rej | ⟨_,rfl,idle⟩) | ⟨t,next,_,path⟩
      · simp [Ladder.trace,rej] at ex
      · revert ex
        simpa only [Ladder.trace,idle,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,
          Bool.false_eq_true,ite_false] using ih
      · revert ex
        simpa only [Ladder.trace,next,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,
          Bool.false_eq_true,ite_false] using path.sites rest

/-- The scheduler can also yield between kernel exit stages. The same
    live witness supplies the site and the rank after every accepted decision. -/
theorem SiteTrace.ofExpiryInvariant {l : Launch} (I : ExpiryInvariant l (fun _ => False))
    (sites : ∀ {s n}, I.live s n → SiteState l s) {s n} (live : I.live s n) : SiteTrace l s := by
  intro ds
  induction ds generalizing s n with
  | nil => exact fun _ => sites live
  | cons d ds ih =>
    cases go : Engine.step P s d with
    | reject | gap | brokenInvariant => simp [Ladder.trace,go]
    | next t es =>
      cases exited : (Ladder.exitStatus? es).isSome with
      | true => simp [Ladder.trace,go,exited]
      | false =>
        simp only [Ladder.trace,go,exited,Bool.false_eq_true,ite_false]
        by_cases trigger : ∃ f a, d = .trigger f a
        · obtain ⟨f,a,rfl⟩ := trigger
          rcases engine_trigger_every P s f a with rejected | ⟨_,_,_,_,_,_,_,next,_⟩
          · rw [rejected] at go; cases go
          · rw [next] at go; cases go
            exact ih (I.expiry live next)
        · obtain impossible | ⟨_,_,turn⟩ := I.turn live
          · exact impossible.elim
          have rule := turn d (fun f a eq => trigger ⟨f,a,eq⟩)
            (noOutsidePipeActions_of_ne fun _ hid => by
              subst hid
              exact engine_externalPipeEnd_ne_next go)
          by_cases external : RejectExternal d = true
          · simp only [external,ite_true,go] at rule
            cases rule
          · simp only [external,ite_false,Step,go,exited,Bool.false_eq_true] at rule
            obtain ⟨_,_,_,j,hj,_⟩ := rule
            exact ih hj

private theorem exhaustedAppend {s : KernelState} (ds tail : List Decision)
    (valid : (Ladder.trace P s (ds++tail)).ending = .exhausted) :
    (Ladder.trace P (Ladder.trace P s ds).state tail).ending = .exhausted ∧
    (Ladder.trace P s (ds++tail)).state = (Ladder.trace P (Ladder.trace P s ds).state tail).state := by
  induction ds generalizing s with
  | nil => exact ⟨valid,rfl⟩
  | cons d ds ih =>
    cases go : Engine.step P s d with
    | reject | gap | brokenInvariant => simp [Ladder.trace,go] at valid
    | next t es =>
      cases done_ : (Ladder.exitStatus? es).isSome with
      | true => simp [Ladder.trace,go,done_] at valid
      | false =>
        simp only [List.cons_append,Ladder.trace,go,done_,Bool.false_eq_true,ite_false] at valid ⊢
        exact ih valid

/-- Attach terminal site coverage to the launch's actual decision prefix. -/
theorem SiteTrace.factAfter {l : Launch} {ds tail : List Decision}
    (sites : SiteTrace l (Concrete.atPrefix l ds))
    (valid : (Ladder.trace P l.initial (ds++tail)).ending = .exhausted) : SiteFacts l (ds++tail) := by
  obtain ⟨ex,state⟩ := exhaustedAppend ds tail valid
  apply SiteState.facts
  change SiteState l (Ladder.trace P l.initial (ds++tail)).state
  rw [state]
  exact sites tail ex

/-- Apply the cleanup suffix to a physical prefix of any caller's row. -/
theorem SiteTrace.atPrefix {l : Launch} {ds : List Decision} (start : SiteTrace l (Concrete.atPrefix l ds))
    (tail : List Decision) (valid : (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted) :
    SiteFacts l (ds ++ tail) :=
  start.factAfter valid

theorem SiteTrace.interval {l : Launch}
    (start : ∀ {s}, Here Concrete.carry l .exit s → SiteTrace l s) : SiteInterval l .exit none := by
  intro ds tail boundary valid
  exact .inl ((start boundary.1).factAfter valid)

end ProvableZdr.Llama2c.Main.Exit
