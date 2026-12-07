import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerHandoff
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SitePC
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Decode
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Cleanup.InstructionFacts

structure TokenizerStart (l : Launch) (ds : List Decision) (H : HeapState) (x : VMState) : Prop where
  cut : CutState l .transformerBack ds H
  state : atPrefix l ds=x.machine
  normal : (Ladder.trace P l.initial ds).ending=.exhausted

def TokenizerPosition (l : Launch) (ds : List Decision) (H : HeapState)
    (start : VMState) (p : List Decision) (now : VMState) : Prop :=
  Travel Img.instrs start (fun s => ¬Here carry l .tokenizer s) p now ∧ ∃ g u j, TokenizerSource l ds H g ∧
    StepsN Img.image j (tokenizerSource g) u ∧ j≤10 ∧ AtThread l.tid now u ∧ OnlyTask now.machine l.tid

variable {l : Launch} {ds : List Decision} {H : HeapState} {start y : VMState} {p : List Decision}

theorem tokenizerStartAt (ds : List Decision) (normal : (Ladder.trace P l.initial ds).ending=.exhausted)
    (at_ : SiteBoundary l .transformerBack ds) :
    ∃ H x, TokenizerStart l ds H x ∧ TokenizerPosition l ds H x [] x ∧
      AtThread l.tid x (tokenizerSource (atPrefix l ds)) ∧ OnlyTask x.machine l.tid := by
  obtain ⟨here,H,cut⟩ := at_
  obtain ⟨u,ent,ag,run,only⟩ := enterCutNil here Img.instrs
  have place : Thread.enter Img.image Cut.transformerBack.block.1 Cut.transformerBack.block.2
      (argsOf (Machine.ThreadContext.capture (atPrefix l ds))) (atPrefix l ds).external [] =
      some (tokenizerSource (atPrefix l ds)) := by
    change Thread.enter Img.image "main" _ _ _ []=_
    rw [Thread.enter_of_func Main.lookup]; rfl
  obtain rfl := Option.some.inj (place.symm.trans ent)
  exact ⟨H,_,⟨cut,rfl,normal⟩,⟨.start,_,_,0,.start cut here.1,.zero _,by decide,⟨ag,run⟩,only⟩,⟨ag,run⟩,only⟩

private theorem stored {g u j} (path : StepsN Img.image j (tokenizerSource g) u)
    (active : AtThread l.tid y u) : y.machine.external={g.external with backing:=y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

theorem TokenizerPosition.physical (begin_ : TokenizerStart l ds H start)
    (pos : TokenizerPosition l ds H start p y) :
    Llama2c.Safe l.initial y.machine l.tid l.ports ∧ PipeFrame l y.machine ∧
    (∀ id, y.machine.external.socket? id=none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨walk,g,u,j,src,path,le,active,only⟩ := pos
  have mem := stored path active
  refine ⟨?_,pipeFrameBacking src.timed.files.endpoints mem,fun id => ?_,?_⟩
  · by_cases last : j=10
    · subst j
      have boundary := tokenizerHandoff begin_.cut src begin_.state begin_.normal walk path active
      exact (walk.prefix begin_.normal begin_.state).2.1 ▸ boundary.1.1.2.2
    obtain ⟨_,files,_⟩ := tokenizerInside src.layout path (by omega) src.timed.kernel.filesApart
    exact safeBacking src.timed.safe mem (by rw [←active.relation.store]; exact files.2.2)
  · rw [mem]; exact src.timed.kernel.socketAbsent id
  · obtain ⟨_,_,staged,_,_⟩ := src.timed.kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem TokenizerPosition.before (begin_ : TokenizerStart l ds H start)
    (pos : TokenizerPosition l ds H start p y) (before : ¬Here carry l .tokenizer y.machine) :
    publicRequest y.machine (Machine.ThreadContext.capture y.machine).RIP=none ∧
    SiteFacts l (ds++p) ∧ Decoded y.machine := by
  obtain ⟨walk,g,u,j,src,path,le,active,_⟩ := pos
  have reached := (walk.prefix begin_.normal begin_.state).2.1
  by_cases last : j=10
  · subst j
    exact (before (reached ▸ (tokenizerHandoff begin_.cut src begin_.state begin_.normal walk path active).1)).elim
  have fn := (tokenizerInside src.layout path (by omega) src.timed.kernel.filesApart).1
  exact ⟨inlineRequestNone active reached.symm (.inl fn),inlineSiteFacts active reached.symm (.inl fn),
    mainOrStrcmpDecoded active (.inl fn)⟩

theorem TokenizerPosition.atPC (begin_ : TokenizerStart l ds H start)
    (pos : TokenizerPosition l ds H start p y) {q} (actual : Travel Img.instrs start (fun s => ¬Here carry l .tokenizer s) q y)
    (pc : (Machine.ThreadContext.capture y.machine).RIP=Cut.tokenizer.pc) : SiteBoundary l .tokenizer (ds++q) := by
  obtain ⟨_,g,u,j,src,path,le,active,_⟩ := pos
  by_cases last : j=10
  · subst j; exact tokenizerHandoff begin_.cut src begin_.state begin_.normal actual path active
  exact (inlineNotTokenizer active (actual.prefix begin_.normal begin_.state).2.1.symm
    (tokenizerInside src.layout path (by omega) src.timed.kernel.filesApart).1 pc).elim

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
