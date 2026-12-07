import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerFirstReturn
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerObserve
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerRestart
import ProvableZdr.Llama2c.Main.Cleanup.AllocatorScope
import ProvableZdr.Llama2c.Main.Cleanup.FreePhysics

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng ScratchDepth.Interior

private theorem samplerBeforeReturn {l ds H start now x} (cut : CutState l .sampler ds H)
    (depth : AllocatorStackBound l Img.instrs ds start samplerStack)
    (inside : AllocatorInterior l Img.instrs ds start samplerStack now x) :
    ¬RowStop l .sampler (atPrefix l ds) x.machine := by
  intro done_
  have sp := congrArg BitVec.toNat done_.2
  have high := (samplerStackLimits (show SamplerSlot l H (atPrefix l ds) from cut.extra.1)).2
  rw [←inside.physical.2,BitVec.toNat_add,Nat.mod_eq_of_lt (by exact high)] at sp
  have bound := depth inside
  change (reg (atPrefix l now) .rsp).toNat=(reg (atPrefix l ds) .rsp).toNat+8 at sp
  omega

/-- Use the same physical return for the machine game and the handoff of
the site's receipt census. Every earlier visit to the wrapper still has the
entry caller word and the 256000-byte request. -/
theorem samplerScopeAt {l ds H start t b}
    (cut : CutState l .sampler ds H) (here : Here carry l .sampler (atPrefix l ds))
    (normal : (Ladder.trace P l.initial ds).ending=.exhausted)
    (state : atPrefix l ds=start.machine)
    (enter : Thread.enterFn Img.image "malloc" (samplerMappedCall l H start.machine).call.args
      start.machine.external samplerStack=some t)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (F : CallerFrame l Img.instrs (RowStop l .sampler (atPrefix l ds))) :
    Cleanup.AllocatorScope l (mallocSpec (HeapReply (some l.tid))) (samplerMappedCall l H (atPrefix l ds))
      ds start samplerStack .samplerBack (RowStop l .sampler (atPrefix l ds)) b
      (fun now x => ∃ p, now=ds++p ∧ F.holds x) F := by
  have bounds := samplerObserved here cut state enter ag run only
  have walked := samplerPhysicalWalk cut ⟨here,H,cut⟩ state enter ag run only
  obtain ⟨pcs,identity,request⟩ := samplerReach here cut state enter ag run only
  have root := samplerLiveHere cut here.1 normal state bounds.stackBound
  refine ⟨fun ⟨_,_,held⟩ => held,?_,fun inside go => Cleanup.freeObserved walked bounds.observed inside go,
    ?_,fun inside _ done_ => (samplerBeforeReturn cut bounds.stackBound inside done_).elim,
    state ▸ samplerRankedReturn here cut state enter ag run only,fun _ _ h => h.elim,?_⟩
  · rintro now x d y inside ⟨p,rfl,held⟩ early go _
    exact ⟨p++[d],List.append_assoc ..,F.keepWithPipe held early go ((F.pipes held early).effects (step_next go).1)⟩
  · rintro now x inside ⟨p,rfl,held⟩
    exact samplerInteriorSites here cut pcs identity request bounds.stackBound inside (F.safe held)
  · rintro now x rs u o inside ⟨p,rfl,held⟩ _ ag' run' ret post
    refine ⟨_,samplerGuardedRet cut.extra.1 here.1 post,?_⟩
    intro i y early go good back _
    obtain ⟨finished,boundary⟩ := samplerFirstReturn cut here.1 root enter ag run only pcs identity request inside
      (F.safe held) (F.pipes held early).frame ⟨ag',run'⟩ ret post go ⟨good,back⟩
    exact .finish finished boundary

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
