import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerDecisions
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionSpan
import LinuxUserProofs.VM.GrowthSite

namespace ProvableZdr.Llama2c.Composition.TransformerEnter
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec Llama2c.Main.Cleanup

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private noncomputable abbrev machine (l : Launch) (ds : List Decision) :=
  launchThread Img.image (atPrefix l ds) l.tid (some (before (atPrefix l ds)))

private theorem atStart {l ds} (here : Here carry l .parsed (atPrefix l ds))
    (normal : (Ladder.trace P l.initial ds).ending = .exhausted) :
    Cursor l ds [] (machine l ds) 0 (before (atPrefix l ds)) (atPrefix l ds).external := by
  obtain ⟨ag,run,only⟩ := admitted here Img.instrs
  exact ⟨OutsidePrefix.start normal,by simp [machine,launchThread],.start,ag,run,only,by decide,.zero _⟩

private def frame {l ds H} (cut : CutState l .parsed ds H) (at_ : At l .parsed (atPrefix l ds)) :
    InstructionFacts.SpanFacts l Img.instrs .checkpoint ds where
  holds turns x := ∃ j t m, Cursor l ds turns x j t m
  safe := by
    rintro _ _ ⟨_,_,_,p⟩
    exact p.safe cut at_
  network := by
    rintro _ _ ⟨_,_,_,p⟩ id event
    exact engine_network_absent id event ((p.kernel cut at_).socketAbsent id)
  zombies := by
    rintro _ _ ⟨_,_,_,p⟩
    obtain ⟨_,_,stage,_,_⟩ := (p.kernel cut at_).staged
    exact stage.zombies
  outside := by
    rintro _ _ ⟨_,_,_,p⟩ before_
    exact p.noHeap cut at_ (p.proper cut at_ before_)
  sites := by
    rintro _ _ ⟨_,_,_,p⟩ before_
    exact p.site cut at_ (p.proper cut at_ before_)
  observe := by
    rintro _ _ i ⟨_,_,_,p⟩ before_
    exact (p.observe cut at_ (p.proper cut at_ before_)).1 i
  keepRun := by
    rintro _ _ _ _ ⟨_,_,_,p⟩ before_ go
    obtain ⟨_,next⟩ := p.running cut at_ (p.proper cut at_ before_) go
    exact ⟨_,_,_,next⟩
  keepSchedule := by
    rintro _ _ ⟨_,_,_,p⟩ before_ go
    exact ⟨_,_,_,p.schedule cut at_ (p.proper cut at_ before_) (step_next go).1⟩
  keepTrigger := by
    rintro _ _ _ _ _ ⟨_,_,_,p⟩ before_ go
    obtain ⟨_,_,next⟩ := p.trigger cut at_ (p.proper cut at_ before_) go
    exact ⟨_,_,_,next⟩
  endpoint := by
    rintro _ _ ⟨j,t,m,p⟩ _ _ pc
    by_cases smaller : j<35
    · exact ((p.observe cut at_ smaller).2 Cut.checkpoint.pc (by decide) pc).elim
    · obtain rfl : j=35 := by have := p.count; omega
      exact p.endpoint cut at_

/-- Validate the parsed release options and enter read_checkpoint. Every proper
    prefix stays outside the heap entry sites and outside exit. -/
theorem legAndInterval (l : Launch) : Leg carry l .parsed .checkpoint ∧ SiteInterval l .parsed (some .checkpoint) := by
  apply InstructionFacts.SpanFacts.legAndInterval (G:=Img.instrs) (by decide) (35 + armedCount l.initial.external)
  rintro ds normal ⟨here,H,cut⟩
  let start := atStart here normal
  obtain ⟨c,_,_,route⟩ := start.ready cut here.1
  exact ⟨frame cut here.1,machine l ds,35,rfl,
    ⟨.start,⟨0,_,_,start⟩,_,_,start.agree,start.run,start.only,InstructionFacts.LocalPath.ofWalk route.localWalk,rfl⟩,
    Nat.add_le_add_left cut.kernel.armedBound 35⟩

theorem leg (l : Launch) : Leg carry l .parsed .checkpoint := (legAndInterval l).1
theorem sites (l : Launch) : SiteInterval l .parsed (some .checkpoint) := (legAndInterval l).2

end ProvableZdr.Llama2c.Composition.TransformerEnter
