import ProvableZdr.Llama2c.RunState.Machine.WriterShutdown
import ProvableZdr.Llama2c.Main.Cleanup.RowSuffixCore

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Llama2c.Main.Exit Llama2c.Main.Cleanup

/-- Resource facts along a terminating suffix. The ExitPath supplies progress,
    the permitted observations and the exact exit words. -/
structure TerminalResources (l : Launch) (I : State image → Prop) : Prop where
  agree : ∀ {x}, I x → Agrees instrs.lifting x
  pipes : ∀ {x}, I x → PipeFrame l x.machine
  request : ∀ {x e}, I x → PendingPipe l x.machine e → PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e)
  reject : ∀ {x d}, I x → RejectExternal d=true → Engine.step P x.machine d=.reject
  count : ∀ {x d t es}, I x → (∀ f a, d≠.trigger f a) → Engine.step P x.machine d=.next t es →
    armedCount t.external≤armedCount x.machine.external
  advance : ∀ {x d t es}, I x → Engine.step P x.machine d=.next t es →
    (Ladder.exitStatus? es).isSome=false → ∃ y, (linuxUserVM image instrs.knows).step x d=.next y es ∧ I y

private theorem terminalTurn {l s n} (game : ToCut l (fun _ => False) s n) :
    Safe l.initial s l.tid l.ports ∧ Advance s ∧
      ∀ d, NoOutsidePipeActions d → Step l.initial l.tid l.ports (ToCut l (fun _ => False)) s n d := by
  let g := segmentOfToCut (l:=l) (stop:=fun _ => False) (start:=(·=s)) n (fun _ eq => eq ▸ game)
  exact (g.unfold game).resolve_left id

private theorem terminalNext {l s n t d} (game : ToCut l (fun _ => False) s n)
    (go : Engine.step P s d=.next t []) :
    Observed l s d ∧ ∃ j, ToCut l (fun _ => False) t j ∧ j+Ladder.productive [d]≤n := by
  have step := (terminalTurn game).2.2 d
    (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next go)
  simp only [Step,go,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,Bool.false_eq_true,ite_false] at step
  exact ⟨⟨step.1,step.2.1⟩,step.2.2.2⟩

private def terminalInvariant {l I} (frame : TerminalResources l I) (stop : KernelState → Prop) : ExpiryInvariant l stop where
  live s n := (∃ x, x.machine=s ∧ I x) ∧ ToCut l (fun _ => False) s n
  facts := fun ⟨_,game⟩ _ => game.facts id
  turn := by
    rintro s n ⟨⟨x,rfl,h⟩,game⟩
    obtain ⟨safe,productive,moves⟩ := terminalTurn game
    refine .inr ⟨safe,productive,fun d _ passive => ?_⟩
    by_cases ext : RejectExternal d=true
    · simpa only [ext,ite_true] using frame.reject h ext
    rw [ite_eq_right ext]
    have move := moves d passive
    cases go : Engine.step P x.machine d with
    | reject => simp [Step,go]
    | gap | brokenInvariant => simp [Step,go] at move
    | next t es =>
      simp only [Step,go] at move ⊢
      refine ⟨move.1,move.2.1,?_⟩
      cases ended : (Ladder.exitStatus? es).isSome with
      | true => simpa only [ended,ite_true] using move.2.2
      | false =>
        simp only [ended,Bool.false_eq_true,ite_false] at move ⊢
        obtain ⟨events,j,tail,rank⟩ := move.2.2
        obtain ⟨y,step,next⟩ := frame.advance h go ended
        have eq := (step_next step).1.symm.trans go
        exact ⟨events,j,⟨⟨y,(by injection eq),next⟩,tail⟩,rank⟩
  count := fun ⟨⟨_,eq,h⟩,_⟩ ordinary go => eq ▸ frame.count h ordinary (eq ▸ go)
  expiry := by
    rintro s n f a t ⟨⟨x,rfl,h⟩,game⟩ go
    obtain ⟨y,step,next⟩ := frame.advance h go rfl
    have eq := (step_next step).1.symm.trans go
    obtain ⟨j,tail,bound⟩ := (terminalNext game go).2
    exact ⟨⟨y,(by injection eq),next⟩,tail.weaken (by omega)⟩

private theorem traceState {s : KernelState} (p ds : List Decision) (ex : (Ladder.trace P s (p++ds)).ending=.exhausted) :
    (Ladder.trace P (Ladder.trace P s p).state ds).ending=.exhausted ∧
    (Ladder.trace P s (p++ds)).state=(Ladder.trace P (Ladder.trace P s p).state ds).state := by
  induction p generalizing s with
  | nil => exact ⟨ex,rfl⟩
  | cons d p ih =>
    cases step : Engine.step P s d with
    | reject | gap | brokenInvariant => simp [Ladder.trace,step] at ex
    | next t es =>
      cases ended : (Ladder.exitStatus? es).isSome with
      | true => simp [Ladder.trace,step,ended] at ex
      | false =>
        simp only [List.cons_append,Ladder.trace,step,ended,Bool.false_eq_true,ite_false] at ex ⊢
        exact ih ex

/-- Use a terminating suffix at an early exit of any native row. The separate
    initial timer allowance bounds both the original game and its expiry frame. -/
theorem terminalRowSuffix {l I site outer now x n budget} (frame : TerminalResources l I) (h : I x)
    (path : ExitPath l x.machine n) (state : atPrefix l now=x.machine)
    (room : n+armedCount x.machine.external≤budget) : RowSuffix l site outer budget now x := by
  let inv := terminalInvariant frame (RowStop l site outer)
  let live (_ : List Decision) (y : State image) :=
    I y ∧ ∃ k, ToCut l (fun _ => False) y.machine k ∧ k+armedCount y.machine.external≤budget
  let walk : RowWalk l site outer instrs live := {
    safe := fun ⟨_,_,game,_⟩ => (terminalTurn game).1
    pipe := fun ⟨held,_⟩ => frame.pipes held
    request := fun ⟨held,_⟩ _ => frame.request held
    observe := fun ⟨_,_,game,_⟩ _ _ go => (terminalNext game (step_next go).1).1
    budget := budget
    step := by
      rintro p y z d ⟨held,k,game,bound⟩ _ go _
      have accepted := (step_next go).1
      obtain ⟨yy,same,hz⟩ := frame.advance held accepted rfl
      cases same.symm.trans go
      obtain ⟨j,tail,small⟩ := (terminalNext game accepted).2
      have count : armedCount z.machine.external≤armedCount y.machine.external := by
        by_cases ext : ∃ f a, d=.trigger f a
        · obtain ⟨f,a,rfl⟩ := ext
          rcases (frame.agree held).trigger_every f a with rej|⟨_,_,_,_,_,_,_,step,spent⟩
          · rw [rej] at go; contradiction
          · cases step.symm.trans go; omega
        · exact frame.count held (fun f a eq => ext ⟨f,a,eq⟩) accepted
      exact ⟨hz,j,tail,by omega⟩
    externalStep := by
      rintro p y d ⟨held,k,game,bound⟩ ext
      cases d with
      | reapExternal pid => exact .inl (frame.reject held rfl)
      | network id event => exact .inl (frame.reject held rfl)
      | trigger f a =>
        rcases (frame.agree held).trigger_every f a with rej|⟨_,_,_,_,_,_,_,go,spent⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr ⟨f,a,_,rfl,go,inv,k,inv.expiry ⟨⟨y,rfl,held⟩,game⟩ (step_next go).1,by omega⟩
      | _ => contradiction
    reads := fun ⟨_,_,game,_⟩ _ => (game.facts fun h => h).reads
    calls := fun ⟨_,_,game,_⟩ _ => (game.facts fun h => h).calls }
  refine ⟨⟨_,walk,[],⟨h,n,path.game,room⟩,Nat.le_refl _⟩,⟨inv,n,⟨⟨x,rfl,h⟩,path.game⟩,room⟩,?_⟩
  intro ds ex
  obtain ⟨done_,equal⟩ := traceState now ds ex
  apply Or.inl;apply SiteState.facts
  change SiteState l (Ladder.trace P l.initial (now++ds)).state
  rw [equal];rw [←state] at path
  exact path.sites ds done_

end ProvableZdr.Llama2c.RunState.Machine
