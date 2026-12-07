import ProvableZdr.Llama2c.Parts.Checkpoint.FopenEntry.Game
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Fread

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenEntry
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior Mallocng.ScratchDepth.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointEntryStages Llama2c.ReadCheckpoint.CheckpointClosure
open ConfigSites

def PointInCall (l : Launch) (S : CallsSpec false) (c : S.Ctx)
    (ds : List Decision) (start : State image) (outer : List (Frame KernelData))
    (n : Nat) (x : State image) : Prop :=
  ∃ p rs, AllocatorInterior l instrs ds start outer (ds ++ p) x ∧ NativeReplies l ds (ds ++ p) rs ∧
    ScopedRank l S c outer n rs x ∧ ReaderPhysical l x.machine ∧ KernelFacts l x.machine

theorem replayGame {l S c ds start outer b}
    (rules : CallObligations l S c ds start outer)
    (checked : GenericRankedReturnLogged l ds start outer S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (pop : ∀ o rs, S.post c o rs → ∃ v, Thread.ret image outer o = .next v)
    (finish : ∀ {p z u o rs i y v},
      AllocatorInterior l instrs ds start outer (ds ++ p) z →
      NativeReplies l ds (ds ++ p) rs → Running z l.tid u → ReturnThread image outer o u →
      S.post c o rs → Thread.ret image outer o = .next v →
      (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      ReaderPhysical l y.machine → KernelFacts l y.machine → ReaderGame l b y)
    {n x} (point : PointInCall l S c ds start outer n x) : ReaderGame l (b+n) x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨_,_,_,_,rank,_⟩ := point
      exact (Nat.not_lt_zero _ rank.positive).elim
    | succ n =>
      let state := PointInCall l S c ds start outer (n+1)
      have motion {p y rs} (inside : AllocatorInterior l instrs ds start outer (ds ++ p) y)
          (log : NativeReplies l ds (ds ++ p) rs) (rank : ScopedRank l S c outer (n+1) rs y)
          (phys : ReaderPhysical l y.machine) (ker : KernelFacts l y.machine) := by
        have inv {z d} (go : (linuxUserVM image instrs.knows).step y d = .next z []) :=
          rules.stepInv inside log rank phys ker (fun run ret => pop _ _ (checked.post inside log run ret)) go
        exact rank.ordinary (stop:=fun _ z => ReaderGame l b z) inside log checked.post noExit (fun a z go => by
          by_cases atPipe : ∃ e, PendingPipe l y.machine e
          · obtain ⟨e,pend⟩ := atPipe
            exact ((rules.pipes inside log rank phys ker).pending e pend).choose_spec.advance
          exact advanceOfProductive (step_next go).1 rfl) (fun ag run ret post => by
            obtain ⟨v,hv⟩ := pop _ _ post
            exact ⟨v,hv,fun i z go ag' run' only' => finish inside log run ret post hv go ag' run' only' (inv go).1 (inv go).2⟩)
      apply GameTurn.game (b:=b+n) (S:=state) _ point
      constructor
      · rintro y ⟨_,_,ins,log,rank,phys,ker⟩
        have reads := rules.reads ins log rank phys ker
        have calls := rules.calls ins log rank phys ker
        generalize (n + 1) = budget at rank
        cases rank with
        | running ag run _ _ => exact StateFacts.of_running ag run
        | pending _ call _ _ => exact StateFacts.of_pendingCall_reads call.pending reads calls
      · rintro y ⟨_,_,_,_,_,phys,_⟩; exact phys.1
      · rintro y ⟨_,_,ins,log,rank,phys,ker⟩; exact rules.pipes ins log rank phys ker
      · rintro y ⟨_,_,ins,log,rank,phys,ker⟩; exact (motion ins log rank phys ker).1
      · rintro y ⟨_,_,_,_,_,_,ker⟩; exact ker.armedBound
      · rintro y ⟨p,rs,ins,log,rank,phys,ker⟩ d passive
        have more {z j d} (go : (linuxUserVM image instrs.knows).step y d = .next z [])
            (inside : AllocatorInterior l instrs ds start outer ((ds ++ p) ++ [d]) z)
            (next : ScopedRank l S c outer j (replyAfter rs y.machine d) z) :
            PointInCall l S c ds start outer j z := by
          have actual := log.step d
          rw [ins.physical.2] at actual
          have inv := rules.stepInv ins log rank phys ker (fun run ret => pop _ _ (checked.post ins log run ret)) go
          exact ⟨p ++ [d],_,by simpa only [List.append_assoc] using inside,
            by simpa only [List.append_assoc] using actual,next,inv⟩
        by_cases ext : External d
        · cases d with
          | trigger f a =>
            rcases rank.agrees.trigger_every f a with rej | ⟨_,_,_,_,_,_,_,go,_⟩
            · exact .reject (step_reject.mp rej)
            exact .trigger rfl go (more go (ins.step (by rintro ⟨_,_,_,h,_⟩; cases h) go)
              (rank.expiryLogged checked ins log go))
          | reapExternal pid =>
            obtain ⟨_,_,hs,_,_⟩ := ker.staged
            exact .reject (engine_reap_noExternalZombie pid hs.zombies)
          | network id ev => exact .reject (engine_network_absent id ev (ker.socketAbsent id))
          | _ => exact ext.elim
        rcases (motion ins log rank phys ker).2 d passive ext with reject | ⟨tid,rfl,sched⟩ | ⟨z,go,files,path⟩
        · exact .reject reject
        · exact .schedule ⟨_,rfl⟩ sched
        have obs : Observed l y.machine d := by
          by_cases pipe : PipeReplyAt l y.machine d
          · cases d <;> try contradiction
            obtain ⟨e,pending⟩ := pipe
            obtain ⟨r,returned⟩ := (rules.pipes ins log rank phys ker).effects (step_next go).1 e pending
            obtain ⟨_,_,completed,_,_,_,allowed,_⟩ := returned.completed
            exact ⟨by simpa [Composition.callAt,completed] using allowed,by simp [Composition.decodeAt]⟩
          exact rules.observeOther ins log rank phys ker pipe go
        refine .progress ext (by cases d <;> first | rfl | exact (ext trivial).elim) go obs ?_ ?_
        · rcases files with ⟨a,rfl⟩ | same
          · exact rules.replyArmed ins log rank phys ker go obs
          · unfold armedCount armedTimers; simp [same]
        · rcases path with end_ | ⟨j,lt,inside,next⟩
          · exact end_.weaken (by omega)
          · exact (ih j lt (more go inside next)).weaken (by omega)

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenEntry
