import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerScope
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerTerminal
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AllocatorWrites
import ProvableZdr.Llama2c.Main.Cleanup.FreeWalk
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior
import ProvableZdr.Llama2c.Pipe.Device
import ProvableZdr.Llama2c.CallLegs.Contract

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng ScratchDepth.Interior

set_option maxRecDepth 16000

/-- At the release sampler malloc, instantiate both the native admission and
the prefix census with the VM and caller stack selected at this cut. -/
theorem samplerMallocWithSites (l : Launch) :
    NativeCallAt carry l .sampler ∧ SiteInterval l .sampler (some .samplerBack) := by
  let S := mallocSpec (HeapReply (some l.tid))
  have native : SatisfiesCalls Img.image "malloc" S := public_malloc_of_impl (Malloc.Public.malloc_satisfies _)
  let n := callsBudget Img.image "malloc" S 0
  let cap := n+1+armedCount l.initial.external
  let reserve := armedCount l.initial.external+cap
  have admits (ds H) (cut : CutState l .sampler ds H) (here : Here carry l .sampler (atPrefix l ds))
      (ex : (Ladder.trace P l.initial ds).ending=.exhausted) :
      Nonempty (Admission carry l .sampler Img.instrs "malloc" S 0 (reserve+(n+1)) (atPrefix l ds)) ∧
      SitesFrom l .samplerBack ds := by
    let s := atPrefix l ds
    let c := samplerMappedCall l H s
    obtain ⟨t,entered,ag,run,only,segment⟩ := samplerBodyAt here cut
    let x := launchThread Img.image s l.tid (some t)
    have enter : Thread.enterFn Img.image "malloc" c.call.args x.machine.external samplerStack=some t := entered
    have state : atPrefix l ds=x.machine := rfl
    have memory := Calls.AllocatorReplies.PhysicalFacts.entry here.1.2.2 here.2.2.1 cut.kernel.toKernelStore here.1.1.current
    have walked := samplerPhysicalWalk cut ⟨here,H,cut⟩ state enter ag run only
    have forms := samplerObserved here cut state enter ag run only
    obtain ⟨pcs,identity,request⟩ := samplerReach here cut state enter ag run only
    have active {now z} (inside : AllocatorInterior l Img.instrs ds x samplerStack now z) :=
      Calls.AllocatorReplies.interiorFacts WriteForms.mallocWrites walked (fun h => (pcs h).1) memory inside
    have root := samplerLiveHere cut here.1 ex state forms.stackBound
    have returned : Cleanup.FreeRowReturn l .sampler S c ds x samplerStack := by
      refine ⟨fun h => ⟨(active h).safe,(active h).pipe⟩,?_⟩
      intro now z rs u o inside _ agree running ret post
      refine ⟨_,samplerGuardedRet cut.extra.1 here.1 post,?_⟩
      intro i y go agree' back _
      exact (samplerFirstReturn cut here.1 root enter ag run only pcs identity request inside
        (active inside).safe (active inside).pipe ⟨agree,running⟩ ret post go ⟨agree',back⟩).1
    have rank := samplerRankedReturn here cut state enter ag run only
    let w := returned.walkWith (fun h => samplerReturnContinuation h)
      (fun h => externalAtSamplerReturn h) walked forms.observed rank (fun _ _ h => h.elim) cap
    let F := rowFrame ds (Pipe.device l) w
    have pre := samplerMappedPre (show SamplerSlot l H s from cut.extra.1)
      (samplerPreFromSite (samplerEntryFacts ⟨here,H,cut⟩) cut here.1)
    obtain ⟨_,prog,_,init⟩ := segment
    have atEntry : AllocatorInterior l Img.instrs ds x samplerStack ds x := .entryState ex state
    have ranked : Cleanup.AllocatorRank l S c samplerStack (n+1) [] x := .running ag run only (prog.callSteps n [] t init)
    have held : F.holds x := by
      refine ⟨[],by simpa only [List.append_nil] using ex,by simpa only [List.append_nil] using state,.inl ?_⟩
      exact ⟨n+1,[],by simpa only [List.append_nil] using atEntry,by rw [List.append_nil]; exact .start,
        ranked,Nat.add_le_add_left cut.kernel.armedBound (n+1)⟩
    have room : F.expiryBudget≤reserve := Nat.le_refl _
    have scope := samplerScopeAt (b:=reserve) cut here ex state enter ag run only F
    have result := scope.toCut atEntry ⟨[],(List.append_nil ds).symm,held⟩ .start ranked room
    refine ⟨⟨Admission.ofAnnotated c c.call.args samplerStack (Nat.le_refl _) pre only F
      (Nat.le_trans room (Nat.le_add_right ..)) x rfl held ag ?_ result.game⟩,result.sites⟩
    intro u joined
    cases Option.some.inj (enter.symm.trans joined)
    exact run
  constructor
  · refine ⟨Img.instrs,false,S,0,reserve+(n+1),native,?_⟩
    intro s here _
    obtain ⟨ds,H,ex,rfl,cut⟩ := here.2.1
    exact (admits ds H cut here ex).1
  · apply SitesFrom.interval
    rintro ds ⟨here,H,cut⟩ ex
    exact (admits ds H cut here ex).2

namespace Legs
theorem samplerMalloc : ∀ l, NativeCallAt carry l .sampler := fun l => (samplerMallocWithSites l).1

/-- Exact type of the part. The reached prefix already supplies the
native allocation room from the RDI census. -/
theorem samplerMallocField : ∀ l, HeapRoom Concrete.accounts l → NativeCallAt carry l .sampler :=
  fun l _ => samplerMalloc l

theorem samplerMallocSites : ∀ l, SiteInterval l .sampler (some .samplerBack) :=
  fun l => (samplerMallocWithSites l).2
end Legs
end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
