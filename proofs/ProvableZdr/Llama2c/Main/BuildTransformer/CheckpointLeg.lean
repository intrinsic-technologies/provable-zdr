import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnDecisions
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnObserve
import ProvableZdr.Llama2c.Main.BuildTransformer.Interval
import LinuxUserProofs.VM.GrowthSite

namespace ProvableZdr.Llama2c.Composition.CheckpointReturn

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec Llama2c.Main.Cleanup

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private noncomputable abbrev machine (l : Launch) (ds : List Decision) :=
  launchThread Img.image (atPrefix l ds) l.tid (some (before (atPrefix l ds)))

private theorem atStart {l ds} (here : Here carry l .weightsBack (atPrefix l ds))
    (normal : (Ladder.trace P l.initial ds).ending = .exhausted) :
    Cursor l ds [] Img.instrs (machine l ds) 0 (before (atPrefix l ds)) := by
  obtain ⟨ag,run,only⟩ := admitted here Img.instrs
  exact ⟨OutsidePrefix.start normal,by simp [machine,launchThread],.start,ag,run,only,by decide,.zero _⟩

private theorem beforeEnd {l ds turns H x j t} (c : Cursor l ds turns Img.instrs x j t)
    (cut : CutState l .weightsBack ds H) (start : At l .weightsBack (atPrefix l ds))
    (before_ : ¬ Here carry l .checkpointBack x.machine) : j < 8 := by
  apply Nat.lt_of_not_ge
  intro notLess
  obtain rfl : j = 8 := by have := c.count; omega
  exact before_ (c.state ▸ (c.atEnd cut start).1)

private def frame {l ds H} (cut : CutState l .weightsBack ds H) (start : At l .weightsBack (atPrefix l ds)) :
    InstructionFacts l Img.instrs .checkpointBack (Here carry l .checkpointBack) where
  holds x := ∃ turns j t, Cursor l ds turns Img.instrs x j t
  safe := by
    rintro x ⟨_,_,_,c⟩
    exact (c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).safe
  pipes := by
    rintro x ⟨_,_,_,c⟩
    exact (c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).files.endpoints
  network := by
    rintro x ⟨_,_,_,c⟩ id event
    exact engine_network_absent _ _ ((c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).kernel.socketAbsent id)
  zombies := by
    rintro x ⟨_,_,_,c⟩
    obtain ⟨_,_,staged,_,_⟩ := (c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).kernel.staged
    exact staged.zombies
  keepRun := by
    rintro x y i ⟨_,_,_,c⟩ before_ go
    obtain ⟨_,next⟩ := c.runDecision cut start (beforeEnd c cut start before_) go
    exact ⟨_,_,_,next⟩
  keepTrigger := by
    rintro x y file answers ⟨_,_,_,c⟩ go
    obtain ⟨_,next⟩ := c.trigger cut start go
    exact ⟨_,_,_,next⟩
  decode := by
    rintro x y i ⟨_,_,_,c⟩ before_ _
    exact c.observed (beforeEnd c cut start before_)
  endpoint := by
    rintro x th ⟨turns,j,t,c⟩ agree run pc
    have physical := Option.some.inj ((agree.running run).2.2.2.symm.trans pc)
    by_cases less : j < 8
    · have bound := (c.range less).2
      rw [physical] at bound
      exact (by decide : ¬ Cut.checkpointBack.pc.toNat < 0x4020e7) bound |>.elim
    · obtain rfl : j = 8 := by have := c.count; omega
      exact c.state ▸ (c.atEnd cut start).1

/-- The eight instructions of the mapper-return epilogue restore the builder's frame. -/
theorem leg (l : Launch) : Leg carry l .weightsBack .checkpointBack := by
  apply InstructionFacts.SiteLocal.leg Img.instrs (8 + armedCount l.initial.external)
  intro s here
  obtain ⟨ds,H,normal,rfl,cut⟩ := here.2.1
  let start := atPrefix l ds
  let c := atStart here normal
  obtain ⟨o,_,walk⟩ := countedWords start (stack cut.saved)
  have localWalk := LocalExpiry.Walk.ofBlock (fn := Img.Fn.read_checkpoint.ir Img.place_read_checkpoint)
    walk Llama2c.ReadCheckpoint.lookup (by change 0 + 8 ≤ (Img.Fn.read_checkpoint.counts 22).length; decide +kernel) ReturnBlock.localBodies.1
  exact ⟨frame cut here.1,machine l ds,8,rfl,
    ⟨_,_,⟨[],0,_,c⟩,c.agree,c.run,c.only,localWalk,rfl⟩,Nat.add_le_add_left cut.kernel.armedBound 8⟩

private def Interior (l : Launch) (ds : List Decision) : Prop :=
  ∃ start turns H x j t, ds = start ++ turns ∧ CutState l .weightsBack start H ∧
    At l .weightsBack (atPrefix l start) ∧ Cursor l start turns Img.instrs x j t ∧ j < 8

/-- The same walk reaches the rebuilt cut at the exact consumed prefix, including schedules. -/
theorem sites (l : Launch) : SiteInterval l .weightsBack (some .checkpointBack) := by
  apply intervalOfSteps (Interior l)
  · rintro ds ⟨here,H,cut⟩ normal
    exact ⟨ds,[],H,_,0,_,by simp,cut,here.1,atStart here normal,by decide⟩
  · rintro _ ⟨_,_,_,_,_,_,rfl,_,_,c,less⟩
    exact c.site less
  · rintro _ d target events ⟨ds,turns,H,x,j,t,rfl,cut,start,c,less⟩ go _
    have finish {y k u} (next : Cursor l ds (turns++[d]) Img.instrs y k u) :
        Interior l ((ds++turns)++[d]) ∨ ∃ b, some Cut.checkpointBack = some b ∧ SiteBoundary l b ((ds++turns)++[d]) := by
      rw [List.append_assoc]
      by_cases more : k < 8
      · exact .inl ⟨ds,_,H,y,k,u,rfl,cut,start,next,more⟩
      · obtain rfl : k = 8 := by have := next.count; omega
        exact .inr ⟨_,rfl,next.atEnd cut start⟩
    rw [c.state] at go
    obtain ⟨u,one⟩ := c.nextInstruction cut less
    rcases c.agree.lone_running Img.instrs c.run c.only one d with reject | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,run,_,_,_,_⟩ | ⟨file,answers,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp reject] at go; cases go
    · exact finish (c.schedule cut start (step_next sched).1)
    · obtain ⟨_,next⟩ := c.runDecision cut start less run
      exact finish next
    · rcases c.agree.trigger_every file answers with reject | ⟨_,_,_,_,_,_,_,step,_⟩
      · rw [step_reject.mp reject] at go; cases go
      · obtain ⟨_,next⟩ := c.trigger cut start step
        exact finish next
    · obtain ⟨_,_,staged,_,_⟩ := (c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).kernel.staged
      rw [engine_reap_noExternalZombie pid staged.zombies] at go; cases go
    · have no := (c.stores.resources (ReturnStores.Resources.atCut cut start (by decide))).kernel.socketAbsent id
      rw [engine_network_absent id event no] at go; cases go
    · exact (LinuxUserProofs.engine_externalPipeEnd_ne_next go).elim

end ProvableZdr.Llama2c.Composition.CheckpointReturn
