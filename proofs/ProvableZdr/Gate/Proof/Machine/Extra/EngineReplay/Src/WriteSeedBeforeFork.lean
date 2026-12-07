import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedResume
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedSetup

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack Pid1Prov Sub.KfFields
open Sub.Pid1OpenSites.Marker (historyStep)

private theorem beforeForkStep {h s w d u es v i q input sink}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (child : q.child = none) (first : q.pipes[0]? = some input) (apart : input ≠ sink)
    (step : Engine.step P s d = .next u es) (old : UnusedSink s sink) : UnusedSink u sink := by
  have empty : outstandingChild h = none := by
    rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp [Launch.activeChild,active,record,child]
  have noWrite := SeedRows.noSinkWrite (e := ⟨s,d,u,es⟩) after.endpoint.monitor active record first apart
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedSource
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.unusedStep) inv src step old
  intro decision
  cases d with
  | reply answers => exact SeedRows.parentReply inv src after empty noWrite step old
  | resume who answers =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    have actor := inv.endpoint.refined.lifetime.domain.task who
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    obtain rfl : who = pid1 := by simpa [empty] using actor
    exact SeedRows.parentResume src after noWrite step old
  | schedule _ | run _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => cases decision

/-- Every still-childless active attempt keeps the output pipe it recorded at slot one unused.
Its creation is the unique transition that first populates that slot. -/
theorem unusedBeforeFork {h s w i q input sink} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (child : q.child = none) (first : q.pipes[0]? = some input) (second : q.pipes[1]? = some sink)
    (apart : input ≠ sink) : UnusedSink s sink := by
  have reached := inv.reached
  induction reached generalizing w q with
  | boot => simp [monAt,monitor] at record
  | @snoc h s d u es _ ran ih =>
    let e : Edge := ⟨s,d,u,es⟩
    let a := monAt installed h
    let b := observe installed a e
    have evo := historyStep (e := e) inv
    have found : b.attempts[i]? = some q := by simpa [monAt,monitor,e,b,a] using record
    have live : b.active = some i := by simpa [monAt,monitor,e,b,a] using active
    have bound : i < a.attempts.size := by
      apply Nat.lt_of_not_ge
      intro newSlot
      have tiny := (evo.pushed i q newSlot found).2.2.2
      have sz := (Array.getElem?_eq_some_iff.mp second).1
      omega
    let prev := a.attempts[i]
    have row : a.attempts[i]? = some prev := Array.getElem?_eq_getElem bound
    have act := (evo.active_new i live).resolve_right (Nat.not_le_of_lt bound)
    obtain ⟨q',atQ,beg,_,kept,_,_,_,_,_,change⟩ := evo.active_evo i prev act row
    cases Option.some.inj (atQ.symm.trans found)
    have noChild : prev.child = none := by
      cases before : prev.child with
      | none => rfl
      | some t =>
        have same := kept (by simp [before])
        rw [child,before] at same
        cases same
    obtain ⟨v,oldInv⟩ := inv.prefix h.length e (by simp [e])
    have old : Invariant installed h s v := by simpa [e] using oldInv
    have prevSource := SourceFacts.last (e := e) src
    have advance (lo : prev.pipes[0]? = some input) (hi : prev.pipes[1]? = some sink) : UnusedSink u sink :=
      beforeForkStep old prevSource inv act row noChild lo apart ran (ih old prevSource act row noChild lo hi)
    rcases change with same | ⟨_,_,c,id,called,who,nr,created,pushed⟩
    · exact advance (same ▸ first) (same ▸ second)
    · have sz := (Array.getElem?_eq_some_iff.mp second).1
      rw [pushed,Array.size_push] at sz
      by_cases has : 1 < prev.pipes.size
      · rw [pushed,Array.getElem?_push,ite_eq_right (by omega)] at second first
        exact advance first second
      · have size : prev.pipes.size = 1 := by omega
        rw [pushed,Array.getElem?_push,ite_eq_left size.symm] at second
        cases Option.some.inj second
        have creation : PipeAllocationAt h e i 1 q sink := by
          refine ⟨prev,c,act,row,beg.symm,size,?_,called,who,nr,created,q,?_,pushed⟩
          · intro j lt
            rw [pushed,Array.getElem?_push,ite_eq_right (by omega)]
          · exact record
        have fresh := freshAtAllocation creation old prevSource inv src.machine ran
        intro pipe atPipe
        have eq : ({} : LinuxUser.Pipe) = pipe := Option.some.inj (fresh.symm.trans atPipe)
        rw [← eq]
        exact ⟨rfl,rfl⟩

theorem unusedAtFork : UnusedAtFork := by
  intro pre f tid p w v inv src after birth step
  obtain ⟨_,pos,⟨args,called⟩,_,⟨q,act,rec,_,first,second,_⟩,_,apart,_⟩ := birth
  let a := monAt installed pre
  let b := observe installed a f
  have evo := historyStep (e := f) after
  have post : b.attempts[p.attempt]? = some q := by simpa [a,b,monAt,monitor] using rec
  have active : b.active = some p.attempt := by simpa [a,b,monAt,monitor] using act
  have bound : p.attempt < a.attempts.size := by
    apply Nat.lt_of_not_ge
    intro fresh
    have small := (evo.pushed _ q fresh post).2.2.2
    have size := (Array.getElem?_eq_some_iff.mp second).1
    omega
  let prev := a.attempts[p.attempt]
  have record : a.attempts[p.attempt]? = some prev := Array.getElem?_eq_getElem bound
  have on := (evo.active_new _ active).resolve_right (Nat.not_le_of_lt bound)
  obtain ⟨q',same,_,_,_,_,forked,_,_,_,pipes⟩ := evo.active_evo _ prev on record
  cases Option.some.inj (same.symm.trans post)
  have empty := (forked _ _ called rfl rfl rfl (by dsimp; omega)).1
  have unchanged : q.pipes = prev.pipes := by
    rcases pipes with eq | ⟨_,_,c,_,seen,_,nr,_⟩
    · exact eq
    · have n : (57 : Nat) = 293 := (congrArg Call.nr (Option.some.inj (called.symm.trans seen))).trans nr
      contradiction
  rw [unchanged] at first second
  obtain ⟨s,d,u,es⟩ := f
  exact beforeForkStep inv src after on record empty first apart step
    (unusedBeforeFork inv src on record empty first second apart)

/-- The joint pipe at the active child's successful exec still has its empty allocation layout. -/
theorem seedOutput : SeedOutputSrc := seedOutputOfFork unusedAtFork

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
