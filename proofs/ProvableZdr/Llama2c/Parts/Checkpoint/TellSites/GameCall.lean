import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Game
import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.OffsetCalls

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior Mallocng Mallocng.ScratchDepth.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointEntryStages

def CallPoint (l : Launch) (S : CallsSpec false) (c : S.Ctx) (ds : List Decision)
    (x : State image) (outer : List (Frame KernelData)) (n : Nat) (y : State image) : Prop :=
  ∃ p rs, AllocatorInterior l instrs ds x outer (ds++p) y ∧ NativeReplies l ds (ds++p) rs ∧
    ScopedRank l S c outer n rs y ∧ ReaderPhysical l y.machine ∧ KernelFacts l y.machine

theorem callGame {l : Launch} {S : CallsSpec false} {c : S.Ctx} {outer ds x reserve}
    (rules : CallObligations l S c ds x outer)
    (checked : GenericRankedReturnLogged l ds x outer S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (pop : ∀ o rs, S.post c o rs → ∃ v, Thread.ret image outer o = .next v)
    (finish : ∀ {p z u o rs i y v},
      AllocatorInterior l instrs ds x outer (ds ++ p) z →
      NativeReplies l ds (ds ++ p) rs → Running z l.tid u → ReturnThread image outer o u →
      S.post c o rs → Thread.ret image outer o = .next v →
      (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      ReaderPhysical l y.machine → KernelFacts l y.machine → ReaderGame l reserve y)
    {n y} (point : CallPoint l S c ds x outer n y) : ReaderGame l (reserve+n) y := by
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨_,_,_,_,rank,_⟩ := point
      exact (Nat.not_lt_zero _ rank.positive).elim
    | succ n =>
      apply GameTurn.game (S:=CallPoint l S c ds x outer (n+1)) _ point
      have turn {y} (held : CallPoint l S c ds x outer (n+1) y) :
          Composition.Advance y.machine ∧ ∀ d, NoOutsidePipeActions d →
            GameMove l (CallPoint l S c ds x outer (n+1)) (reserve+n) y d := by
        obtain ⟨p,rs,inside,log,rank,physical,kernel⟩ := held
        have inv {z d} (go : (linuxUserVM image instrs.knows).step y d = .next z []) :=
          rules.stepInv inside log rank physical kernel
            (fun run ret => pop _ _ (checked.post inside log run ret)) go
        have pipes := rules.pipes inside log rank physical kernel
        have reply {ans z} (go : (linuxUserVM image instrs.knows).step y (.reply ans) = .next z []) :
            Composition.Advance y.machine := by
          by_cases atPipe : ∃ ev, PendingPipe l y.machine ev
          · obtain ⟨ev,pend⟩ := atPipe; exact (pipes.pending ev pend).choose_spec.advance
          · exact advanceOfProductive (step_next go).1 rfl
        have motion := rank.ordinary (stop := fun _ z => ReaderGame l reserve z) inside log checked.post noExit
          (fun _ _ => reply) (fun ag run ret post => by
            obtain ⟨v,hv⟩ := pop _ _ post
            exact ⟨v,hv,fun i z go ag' run' only' =>
              finish inside log run ret post hv go ag' run' only' (inv go).1 (inv go).2⟩)
        refine ⟨motion.1,fun d passive => ?_⟩
        by_cases ext : External d
        · cases d with
          | trigger f ans =>
            rcases rank.agrees.trigger_every f ans with rej | ⟨_,_,_,_,_,_,_,go,_⟩
            · exact .reject (step_reject.mp rej)
            have r := rank.expiryLogged checked inside log go
            have ins := inside.step (d:=.trigger f ans) (by rintro ⟨_,_,_,h,_⟩; cases h) go
            have lg := log.step (.trigger f ans)
            exact .trigger rfl go ⟨p++[.trigger f ans],rs,by simpa only [List.append_assoc] using ins,
              by simpa only [List.append_assoc,replyAfter] using lg,r,(inv go).1,(inv go).2⟩
          | reapExternal pid =>
            obtain ⟨_,_,hs,_,_⟩ := kernel.staged
            exact .reject (engine_reap_noExternalZombie pid hs.zombies)
          | network id ev => exact .reject (engine_network_absent id ev (kernel.socketAbsent id))
          | _ => exact ext.elim
        rcases motion.2 d passive ext with reject | ⟨tid,rfl,sched⟩ | ⟨z,go,arm,end_⟩
        · exact .reject reject
        · exact .schedule rfl sched
        have observed : Observed l y.machine d := by
          by_cases atPipe : PipeReplyAt l y.machine d
          · cases d <;> try contradiction
            obtain ⟨event,pend⟩ := atPipe
            obtain ⟨_,returned⟩ := (pipes.effects (step_next go).1) event pend
            obtain ⟨_,_,completed,_,_,_,allowed,_⟩ := returned.completed
            exact ⟨by simpa [Composition.callAt,completed] using allowed,by simp [Composition.decodeAt]⟩
          · exact rules.observeOther inside log rank physical kernel atPipe go
        apply GameMove.ordinary ext go observed
        · rcases arm with ⟨ans,rfl⟩ | files
          · exact rules.replyArmed inside log rank physical kernel go observed
          · unfold armedCount armedTimers; rw [files]; exact Nat.le_refl _
        · rcases end_ with done_ | ⟨j,lt,sub,r⟩
          · exact done_.weaken (by omega)
          have lg := log.step d
          rw [inside.physical.2] at lg
          have next := ih j lt (y:=z) ⟨p++[d],_,by simpa only [List.append_assoc] using sub,
            by simpa only [List.append_assoc] using lg,r,(inv go).1,(inv go).2⟩
          exact next.weaken (by omega)
      refine ⟨?_,fun ⟨_,_,_,_,_,phys,_⟩ => phys.1,
        fun ⟨_,_,ins,lg,rank,ph,kf⟩ => rules.pipes ins lg rank ph kf,
        fun h => (turn h).1,fun ⟨_,_,_,_,_,_,kf⟩ => kf.armedBound,fun h => (turn h).2⟩
      rintro z ⟨_,_,ins,lg,rank,ph,kf⟩
      have reads := rules.reads ins lg rank ph kf
      have calls := rules.calls ins lg rank ph kf
      generalize (n + 1) = budget at rank
      cases rank with
      | running ag run _ _ => exact StateFacts.of_running ag run
      | pending _ call _ _ => exact StateFacts.of_pendingCall_reads call.pending reads calls

theorem entryRank {l : Launch} {f S c t v outer x limit} (contract : SatisfiesCalls image f S)
    (bound : S.size c ≤ limit) (pre : S.pre c v x.machine.external)
    (ent : Thread.enterFn image f v x.machine.external outer = some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid) :
    ScopedRank l S c outer (callsBudget image f S limit + 1) [] x := by
  obtain ⟨u, en, game⟩ := contract.budget limit c v x.machine.external bound pre outer
  cases Option.some.inj (en.symm.trans ent)
  obtain ⟨_,progress,_,start⟩ := game _ instrs.lifting l.tid run.current only _ ReplyHistory []
  exact .running ag run only (progress.callSteps _ [] _ start)
end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
