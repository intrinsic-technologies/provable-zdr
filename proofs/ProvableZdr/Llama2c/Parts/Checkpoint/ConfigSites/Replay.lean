import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior Mallocng.ScratchDepth.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- Replay a call up to its first matching return. Its continuation receives
    the prefix ending immediately after that return. -/
theorem replay {l : Launch} {S : CallsSpec false} {c : S.Ctx} {outer ds x}
    (rules : CallObligations l S c ds x outer)
    (checked : GenericRankedReturnLogged l ds x outer S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stop : Pin)
    (pop : ∀ o rs, S.post c o rs → ∃ v, Thread.ret image outer o = .next v)
    (finish : ∀ {p z u o rs i y v},
      AllocatorInterior l instrs ds x outer (ds ++ p) z →
      NativeReplies l ds (ds ++ p) rs → Running z l.tid u → ReturnThread image outer o u →
      S.post c o rs → Thread.ret image outer o = .next v →
      (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      ReaderPhysical l y.machine → KernelFacts l y.machine → stop l ((ds ++ p) ++ [.run i]))
    {p y n rs} (tail : List Decision)
    (inside : AllocatorInterior l instrs ds x outer (ds ++ p) y)
    (log : NativeReplies l ds (ds ++ p) rs) (rank : ScopedRank l S c outer n rs y)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine)
    (live : (Ladder.trace P l.initial ((ds ++ p) ++ tail)).ending = .exhausted) :
    SiteFacts l ((ds ++ p) ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l ((ds ++ p) ++ front) := by
  induction tail generalizing p y n rs with
  | nil => exact .inl (by simpa using rules.interior inside)
  | cons d tail ih =>
    have bad (reject : Engine.step P y.machine d = .reject) : False := by
      obtain ⟨_,_,go,_⟩ := prefixSuccessor live
      rw [inside.physical.2,reject] at go
      cases go
    have inv {z d} (go : (linuxUserVM image instrs.knows).step y d = .next z []) :=
      rules.stepInv inside log rank physical kernel
        (fun run ret => pop _ _ (checked.post inside log run ret)) go
    have more {z j} (go : (linuxUserVM image instrs.knows).step y d = .next z [])
        (ins : AllocatorInterior l instrs ds x outer ((ds ++ p) ++ [d]) z)
        (next : ScopedRank l S c outer j (replyAfter rs y.machine d) z) := by
      have actual := log.step d
      rw [inside.physical.2] at actual
      have h := inv go
      exact ih (p := p ++ [d]) (by simpa only [List.append_assoc] using ins)
        (by simpa only [List.append_assoc] using actual) next h.1 h.2 (by
          simpa only [List.append_assoc,List.singleton_append] using live)
    have cont : stop l ((ds ++ p) ++ [d]) ∨
        SiteFacts l ((ds ++ (p ++ [d])) ++ tail) ∨
        ∃ front rest, tail = front ++ rest ∧ stop l ((ds ++ (p ++ [d])) ++ front) := by
      by_cases ext : External d
      · cases d with
        | trigger file a =>
          rcases rank.agrees.trigger_every file a with reject | ⟨_,_,_,_,_,_,_,go,_⟩
          · exact (bad (step_reject.mp reject)).elim
          · exact .inr (more go (inside.step (by rintro ⟨_,_,_,h,_⟩; cases h) go)
              (rank.expiryLogged checked inside log go))
        | reapExternal pid =>
          obtain ⟨_,_,hs,_,_⟩ := kernel.staged
          exact (bad (engine_reap_noExternalZombie pid hs.zombies)).elim
        | network id ev => exact (bad (engine_network_absent id ev (kernel.socketAbsent id))).elim
        | _ => exact ext.elim
      · have reply {a z} (go : (linuxUserVM image instrs.knows).step y (.reply a) = .next z []) :
            Advance y.machine := by
          by_cases atPipe : ∃ e, PendingPipe l y.machine e
          · obtain ⟨e,pend⟩ := atPipe
            exact ((rules.pipes inside log rank physical kernel).pending e pend).choose_spec.advance
          · exact advanceOfProductive (step_next go).1 rfl
        have motion := rank.ordinary (stop := fun now _ => stop l now) inside log checked.post noExit
          (fun _ _ => reply) (fun ag run ret post => by
            obtain ⟨v,hv⟩ := pop _ _ post
            refine ⟨v,hv,?_⟩
            intro i z go ag' run' only'
            exact finish inside log run ret post hv go ag' run' only' (inv go).1 (inv go).2)
        rcases motion.2 d (passive_of_exhausted P l.initial _ live d (by simp)) ext with
          reject | ⟨tid,rfl,sched⟩ | ⟨z,go,_,end_ | ⟨j,_,ins,r⟩⟩
        · exact (bad reject).elim
        · exact .inr (more sched (inside.step (by rintro ⟨_,_,_,h,_⟩; cases h) sched) rank)
        · exact .inl end_
        · exact .inr (more go ins r)
    rcases cont with hit | seen | ⟨front,rest,rfl,hit⟩
    · exact .inr ⟨[d],tail,rfl,hit⟩
    · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using seen)
    · exact .inr ⟨d::front,rest,rfl,by simpa only [List.append_assoc,List.singleton_append] using hit⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
