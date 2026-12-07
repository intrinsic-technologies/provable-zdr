import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointPhysicalPrefix
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRouteLocal

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Img CheckpointNative

variable {α : Type} {l : Launch} {F : CallerFrame l instrs (Here carry l .weights)}
  {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
  {outer : List (Frame KernelData)} {base : List Decision}

private def Arrives (l : Launch) (F : CallerFrame l instrs (Here carry l .weights))
    (base : List Decision) (outer : List (Frame KernelData)) (now : List Decision)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (acc : List α) (n : Nat) : Prop :=
  ∃ turns y, turns.length ≤ n ∧ Prefix l F base outer (now ++ turns) y ∧ Endpoint l Q (observations l obs now acc turns) y

private theorem arrivesStep {now d acc n} (h : Arrives l F base outer (now ++ [d]) obs Q (observeTurn obs acc (atPrefix l now) d) n) :
    Arrives l F base outer now obs Q acc (n+1) := by
  obtain ⟨turns,y,le,where_,end_⟩ := h
  refine ⟨d::turns,y,by simpa using Nat.succ_le_succ le,?_,end_⟩
  simpa only [List.append_assoc,List.singleton_append] using where_

/-- Exhibit decisions to an endpoint, with native replies supplied by the
    game and their exact successors used for the rest of the run. -/
private theorem reachEnd {n acc source} (game : Suffix l.tid obs Q n acc source)
    (clean : ∀ {a t}, Q a t → ¬ Marked (sizeOf outer) t.stack) :
    ∀ {now x actual}, Prefix l F base outer now x → Running x l.tid actual →
      Shifted source actual → Arrives l F base outer now obs Q acc n := by
  induction game with
  | stop terminal =>
    intro now x actual h run shift
    exact ⟨[],x,Nat.zero_le _,by simpa using h,_,run,.inr ⟨_,terminal,shift⟩⟩
  | @step n acc t u inst tail ih =>
    intro now x actual h run shift
    by_cases boundary : AtFrontier l x
    · obtain ⟨q,r,b⟩ := boundary
      exact ⟨[],x,Nat.zero_le _,by simpa using h,q,r,.inl b⟩
    have inside := h.place.running run
    have moving : frontier actual.fn actual.label = false := Bool.eq_false_iff.mpr (fun e => boundary ⟨_,run,e⟩)
    have rel := running_relation h.agrees run
    obtain ⟨u,next,shift'⟩ := shift.next (by
      obtain ⟨_,_,rfl⟩ := shift
      exact routeLocal (by exact rel.boundary) inside.block moving) inst
    obtain ⟨y,go,run',ag⟩ := instrs.run_step next h.agrees run {}
    have stores := thread_step_store next
    rw [rel.store,(running_relation ag run').store] at stores
    have one : OnlyTask y.machine l.tid := fun i task hit => h.only i task (by rw [stores] at hit; exact hit)
    have after := h.advance boundary go ag one (.user run' (readerGraph.next inside rel.boundary moving next))
    exact arrivesStep (ih after run' shift')
  | @call n acc source args k f fn site cont stack pred keep inst sys ready every rest ih =>
    intro now x actual h run shift
    by_cases boundary : AtFrontier l x
    · obtain ⟨q,r,b⟩ := boundary
      exact ⟨[],x,Nat.zero_le _,by simpa using h,q,r,.inl b⟩
    have rel := running_relation h.agrees run
    have next := shift.syscall (shift.boundary rel.boundary) inst sys
    obtain ⟨y,issue,ag,phase,regs,pending,num,live⟩ := h.agrees.run_call instrs run next sys {}
    have call : CallAt instrs.lifting l.tid args fn f site cont stack pred y regs x.machine.external :=
      ⟨ag,pending,num,live,phase.onlyTask h.only,rel.store ▸ shift.ready keep ready,phase⟩
    have moving : frontier actual.fn actual.label = false := Bool.eq_false_iff.mpr (fun e => boundary ⟨_,run,e⟩)
    obtain ⟨src,dest,saved⟩ := readerGraph.park (h.place.running run) rel.boundary moving next
    have loc : Place l.tid outer y := .pending pending.position src dest saved
    have parked := h.advance boundary issue ag call.alone loc
    have pendingEnd : ¬ AtFrontier l y := by
      rintro ⟨_,active,_⟩
      cases pending.position.symm.trans active.position
    obtain ⟨a,z,go⟩ := (every _ _ _ call).some
    rcases (every _ _ _ call).every a with reject|⟨_,u,accepted,run',one,_⟩
    · rw [reject] at go; contradiction
    cases go.symm.trans accepted
    have tail := rest _ _ _ _ _ _ call go run'
    have after := parked.advance pendingEnd go (ag.reply go) one (loc.reply call go run' one tail clean)
    have reached := ih _ _ _ _ _ _ call go run' after run' (.start _)
    rw [←parked.same] at reached
    exact arrivesStep (arrivesStep reached)

/-- Lift any reader segment at the actual reached thread. The result both
    exhibits an endpoint and classifies arbitrary decision lists, including
    schedules and timer expiries. Execution can reach a reader frontier first
    or stop on the lifted segment's Q with its actual reply log. -/
theorem Prefix.segment {now x source n acc} (h : Prefix l F base outer now x)
    (run : Running x l.tid source) (game : CallsSegment instrs.lifting l.tid obs Q n acc source)
    (clean : ∀ {a t}, Q a t → ¬ Marked (sizeOf outer) t.stack) :
    (∃ turns y, turns.length ≤ n ∧ Prefix l F base outer (now ++ turns) y ∧ Endpoint l Q (observations l obs now acc turns) y) ∧
    ∀ turns, (Ladder.trace P l.initial (now ++ turns)).ending = .exhausted →
      ∃ used rest y, turns = used ++ rest ∧ Prefix l F base outer (now ++ used) y ∧
        Logged l.tid obs Q (observations l obs now acc used) y ∧
        (rest = [] ∨ Endpoint l Q (observations l obs now acc used) y) := by
  obtain ⟨_,progress,_,inv⟩ := game
  have suffix := progress.callSteps _ _ _ inv
  exact ⟨reachEnd suffix clean h run (.start _),
    h.replay routeLocal clean (.user h.agrees run h.only (.start _) suffix)⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
