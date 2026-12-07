import ProvableZdr.Llama2c.Main.BuildTransformer.StateDecisions
import ProvableZdr.Llama2c.Main.BuildTransformer.StateObserve
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionSpan
import LinuxUserProofs.VM.GrowthSite

namespace ProvableZdr.Llama2c.Composition.StateEnter

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec Llama2c.Main.Cleanup

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private noncomputable abbrev machine (l : Launch) (ds : List Decision) :=
  launchThread Img.image (atPrefix l ds) l.tid (some (before (atPrefix l ds)))

private theorem atStart {l ds} (here : Here carry l .checkpointBack (atPrefix l ds))
    (normal : (Ladder.trace P l.initial ds).ending = .exhausted) :
    Cursor l ds [] Img.instrs (machine l ds) 0 (before (atPrefix l ds)) := by
  obtain ⟨ag,run,only⟩ := admitted here Img.instrs
  exact ⟨OutsidePrefix.start normal,by simp [machine,launchThread],.start,ag,run,only,by decide,.zero _⟩

private theorem beforeEnd {l ds turns H x j t} (c : Cursor l ds turns Img.instrs x j t)
    (cut : CutState l .checkpointBack ds H) (start : At l .checkpointBack (atPrefix l ds))
    (before_ : ¬ Here carry l .state x.machine) : j < 4 := by
  apply Nat.lt_of_not_ge
  intro notLess
  obtain rfl : j = 4 := by have := c.count; omega
  exact before_ (c.state ▸ (c.atEnd cut start).1)

private def frame {l ds H} (cut : CutState l .checkpointBack ds H) (start : At l .checkpointBack (atPrefix l ds)) :
    InstructionFacts.SpanFacts l Img.instrs .state ds where
  holds turns x := ∃ j t, Cursor l ds turns Img.instrs x j t
  safe := by
    rintro _ _ ⟨_,_,c⟩
    exact (c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).safe
  network := by
    rintro _ _ ⟨_,_,c⟩ id event
    exact engine_network_absent id event ((c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).kernel.socketAbsent id)
  zombies := by
    rintro _ _ ⟨_,_,c⟩
    obtain ⟨_,_,stage,_,_⟩ := (c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).kernel.staged
    exact stage.zombies
  outside := by
    rintro _ _ ⟨_,_,c⟩ _
    exact c.noHeap cut start
  sites := by
    rintro _ _ ⟨_,_,c⟩ proper
    exact c.site (beforeEnd c cut start proper)
  observe := by
    rintro _ _ _ ⟨_,_,c⟩ proper
    exact c.observed (beforeEnd c cut start proper)
  keepRun := by
    rintro _ _ _ _ ⟨_,_,c⟩ proper go
    obtain ⟨_,next⟩ := c.runDecision cut start (beforeEnd c cut start proper) go
    exact ⟨_,_,next⟩
  keepSchedule := by
    rintro _ _ ⟨_,_,c⟩ _ go
    exact ⟨_,_,c.schedule cut start (step_next go).1⟩
  keepTrigger := by
    rintro _ _ _ _ _ ⟨_,_,c⟩ _ go
    obtain ⟨_,next⟩ := c.trigger cut start go
    exact ⟨_,_,next⟩
  endpoint := by
    rintro _ x ⟨j,t,c⟩ _ _ pc
    by_cases proper : j < 4
    · have lo := (c.range proper).1
      change x.machine.RIP = Cut.state.pc at pc
      rw [pc] at lo
      exact (by decide : ¬ 0x4021c8 ≤ Cut.state.pc.toNat) lo |>.elim
    · obtain rfl : j = 4 := by have := c.count; omega
      exact c.atEnd cut start

/-- The builder computes both allocator arguments, restores RBX and tail-jumps
    to malloc_run_state, preserving the exact decision prefix at the handoff. -/
theorem legAndInterval (l : Launch) : Leg carry l .checkpointBack .state ∧ SiteInterval l .checkpointBack (some .state) := by
  apply InstructionFacts.SpanFacts.legAndInterval (G := Img.instrs) (by decide) (4 + armedCount l.initial.external)
  rintro ds normal ⟨here,H,cut⟩
  let c := atStart here normal
  have steps := walk here
  have localWalk := LocalExpiry.Walk.ofBlock (fn := Img.Fn.build_transformer.ir Img.place_build_transformer)
    steps Calls.Transformer.lookup (by change 0+4 ≤ (Img.Fn.build_transformer.counts 1).length; decide +kernel)
    ReturnBlock.localBodies.2
  exact ⟨frame cut here.1,machine l ds,4,rfl,
    ⟨.start,⟨0,_,c⟩,_,_,c.agree,c.run,c.only,InstructionFacts.LocalPath.ofWalk localWalk,rfl⟩,
    Nat.add_le_add_left cut.kernel.armedBound 4⟩

theorem leg (l : Launch) : Leg carry l .checkpointBack .state := (legAndInterval l).1

theorem sites (l : Launch) : SiteInterval l .checkpointBack (some .state) := (legAndInterval l).2

end ProvableZdr.Llama2c.Composition.StateEnter
