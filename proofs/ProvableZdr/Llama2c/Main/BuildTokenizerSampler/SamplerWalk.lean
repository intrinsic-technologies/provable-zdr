import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerHandoff
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SitePC
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Decode
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Cleanup.InstructionFacts

structure SamplerStart (l : Launch) (ds : List Decision) (H : HeapState) (x : VMState) : Prop where
  cut : CutState l .tokenizerBack ds H
  state : atPrefix l ds=x.machine
  normal : (Ladder.trace P l.initial ds).ending=.exhausted

def SamplerPosition (l : Launch) (ds : List Decision) (H : HeapState)
    (start : VMState) (p : List Decision) (now : VMState) : Prop :=
  Travel Img.instrs start (fun s => ¬Here carry l .sampler s) p now ∧ ∃ g u j, SamplerSource l ds H g ∧
    StepsN Img.image j (samplerSource g) u ∧ j≤6 ∧ AtThread l.tid now u ∧ OnlyTask now.machine l.tid

variable {l : Launch} {ds : List Decision} {H : HeapState} {start y : VMState} {p : List Decision}

theorem samplerStartAt (ds : List Decision) (normal : (Ladder.trace P l.initial ds).ending=.exhausted)
    (at_ : SiteBoundary l .tokenizerBack ds) :
    ∃ H x, SamplerStart l ds H x ∧ SamplerPosition l ds H x [] x ∧
      AtThread l.tid x (samplerSource (atPrefix l ds)) ∧ OnlyTask x.machine l.tid := by
  obtain ⟨here,H,cut⟩ := at_
  obtain ⟨u,ent,ag,run,only⟩ := enterCutNil here Img.instrs
  have place : Thread.enter Img.image Cut.tokenizerBack.block.1 Cut.tokenizerBack.block.2
      (argsOf (Machine.ThreadContext.capture (atPrefix l ds))) (atPrefix l ds).external [] =
      some (samplerSource (atPrefix l ds)) := by
    change Thread.enter Img.image "main" _ _ _ []=_
    rw [Thread.enter_of_func Main.lookup]; rfl
  obtain rfl := Option.some.inj (place.symm.trans ent)
  exact ⟨H,_,⟨cut,rfl,normal⟩,⟨.start,_,_,0,.start cut here.1,.zero _,by decide,⟨ag,run⟩,only⟩,⟨ag,run⟩,only⟩

private theorem stored {g u j} (path : StepsN Img.image j (samplerSource g) u)
    (active : AtThread l.tid y u) : y.machine.external={g.external with backing:=y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

theorem SamplerPosition.physical (begin_ : SamplerStart l ds H start)
    (pos : SamplerPosition l ds H start p y) :
    Llama2c.Safe l.initial y.machine l.tid l.ports ∧ PipeFrame l y.machine ∧
    (∀ id, y.machine.external.socket? id=none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨walk,g,u,j,src,path,le,active,only⟩ := pos
  have mem := stored path active
  refine ⟨?_,pipeFrameBacking src.timed.files.endpoints mem,fun id => ?_,?_⟩
  · by_cases last : j=6
    · subst j
      have boundary := samplerBoundaryAtCall begin_.cut src begin_.state begin_.normal walk path active
      exact (walk.prefix begin_.normal begin_.state).2.1 ▸ boundary.1.1.2.2
    obtain ⟨_,files⟩ := insideBlock path Main.lookup (by change 0+j<6; omega) builderBodies.1
      (show Files g.external g.external from ⟨src.timed.kernel.filesApart,rfl,fun _ _ _ _ => rfl⟩)
    exact safeBacking src.timed.safe mem (by rw [←active.relation.store]; exact files.2.2)
  · rw [mem]; exact src.timed.kernel.socketAbsent id
  · obtain ⟨_,_,staged,_,_⟩ := src.timed.kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem SamplerPosition.before (begin_ : SamplerStart l ds H start)
    (pos : SamplerPosition l ds H start p y) (before : ¬Here carry l .sampler y.machine) :
    publicRequest y.machine (Machine.ThreadContext.capture y.machine).RIP=none ∧
    SiteFacts l (ds++p) ∧ Decoded y.machine := by
  obtain ⟨walk,g,u,j,src,path,le,active,_⟩ := pos
  have reached := (walk.prefix begin_.normal begin_.state).2.1
  by_cases last : j=6
  · subst j
    exact (before (reached ▸ (samplerBoundaryAtCall begin_.cut src begin_.state begin_.normal walk path active).1)).elim
  have fn := (samplerBoundedPrefix path (by omega)).1
  exact ⟨inlineRequestNone active reached.symm (.inl fn),inlineSiteFacts active reached.symm (.inl fn),
    mainOrStrcmpDecoded active (.inl fn)⟩

theorem SamplerPosition.atPC (begin_ : SamplerStart l ds H start)
    (pos : SamplerPosition l ds H start p y) {q} (actual : Travel Img.instrs start (fun s => ¬Here carry l .sampler s) q y)
    (pc : (Machine.ThreadContext.capture y.machine).RIP=Cut.sampler.pc) : SiteBoundary l .sampler (ds++q) := by
  obtain ⟨_,g,u,j,src,path,le,active,_⟩ := pos
  by_cases last : j=6
  · subst j; exact samplerBoundaryAtCall begin_.cut src begin_.state begin_.normal actual path active
  have absent := inlineRequestNone active (actual.prefix begin_.normal begin_.state).2.1.symm
    (.inl (samplerBoundedPrefix path (by omega)).1)
  rw [pc] at absent
  simp [publicRequest,Cut.pc] at absent

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
