import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ModeProgram
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SitePC
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Cleanup.InstructionFacts

structure ModeStart (l : Launch) (ds : List Decision) (H : HeapState) (x : VMState) : Prop where
  cut : CutState l .samplerBack ds H
  state : atPrefix l ds=x.machine
  normal : (Ladder.trace P l.initial ds).ending=.exhausted

def ModePosition (l : Launch) (ds : List Decision) (H : HeapState)
    (start : VMState) (p : List Decision) (now : VMState) : Prop :=
  Travel Img.instrs start (fun s => ¬Here carry l .chat s) p now ∧
    ∃ g c k u j, ModeSource l ds H g ∧ ModeRun g c k ∧ StepsN Img.image j (modeStart g) u ∧
      j≤k ∧ AtThread l.tid now u ∧ OnlyTask now.machine l.tid

variable {l : Launch} {ds : List Decision} {H : HeapState} {start y : VMState} {p : List Decision}

theorem modeStartAt (ds : List Decision) (normal : (Ladder.trace P l.initial ds).ending=.exhausted)
    (at_ : SiteBoundary l .samplerBack ds) :
    ∃ H x, ModeStart l ds H x ∧ ModePosition l ds H x [] x ∧
      AtThread l.tid x (modeStart (atPrefix l ds)) ∧ OnlyTask x.machine l.tid := by
  obtain ⟨here,H,cut⟩ := at_
  obtain ⟨u,ent,ag,run,only⟩ := enterCutNil here Img.instrs
  have place : Thread.enter Img.image Cut.samplerBack.block.1 Cut.samplerBack.block.2
      (argsOf (Machine.ThreadContext.capture (atPrefix l ds))) (atPrefix l ds).external [] =
      some (modeStart (atPrefix l ds)) := by
    change Thread.enter Img.image "main" _ _ _ []=_
    rw [Thread.enter_of_func Main.lookup]; rfl
  obtain rfl := Option.some.inj (place.symm.trans ent)
  have src := ModeSource.start cut here.1
  obtain ⟨c,k,program⟩ := src.enter
  exact ⟨H,_,⟨cut,rfl,normal⟩,⟨.start,_,c,k,_,0,src,program,.zero _,Nat.zero_le _,⟨ag,run⟩,only⟩,⟨ag,run⟩,only⟩

theorem ModePosition.physical (init : ModeStart l ds H start) (pos : ModePosition l ds H start p y) :
    Llama2c.Safe l.initial y.machine l.tid l.ports ∧ PipeFrame l y.machine ∧
    (∀ id, y.machine.external.socket? id=none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨walk,g,c,k,u,j,src,prog,path,le,active,only⟩ := pos
  have mem : y.machine.external={g.external with backing:=y.machine.external.backing} := by
    rw [←active.relation.store]; exact stepsN_store path
  refine ⟨?_,pipeFrameBacking src.timed.files.endpoints mem,fun id => ?_,?_⟩
  · by_cases last : j=k
    · subst j
      have eq := ModeRun.sameEnd path prog.walk.steps
      subst u
      have boundary := chatBoundaryAtCall init.cut src init.state init.normal walk prog.args prog.ret active
      exact (walk.prefix init.normal init.state).2.1 ▸ boundary.1.1.2.2
    have files := (prog.inside src path (by omega)).1.2
    exact safeBacking src.timed.safe mem (by rw [←active.relation.store]; exact files.2.2)
  · rw [mem]; exact src.timed.kernel.socketAbsent id
  · obtain ⟨_,_,staged,_,_⟩ := src.timed.kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem ModePosition.before (init : ModeStart l ds H start) (pos : ModePosition l ds H start p y)
    (before : ¬Here carry l .chat y.machine) :
    publicRequest y.machine (Machine.ThreadContext.capture y.machine).RIP=none ∧ SiteFacts l (ds++p) ∧ Decoded y.machine := by
  obtain ⟨walk,g,c,k,u,j,src,prog,path,le,active,_⟩ := pos
  have reached := (walk.prefix init.normal init.state).2.1
  by_cases last : j=k
  · subst j
    have eq := ModeRun.sameEnd path prog.walk.steps
    subst u
    exact (before (reached ▸ (chatBoundaryAtCall init.cut src init.state init.normal walk prog.args prog.ret active).1)).elim
  have fn := (prog.inside src path (by omega)).1.1
  exact ⟨inlineRequestNone active reached.symm fn,inlineSiteFacts active reached.symm fn,mainOrStrcmpDecoded active fn⟩

theorem ModePosition.atPC (init : ModeStart l ds H start) (pos : ModePosition l ds H start p y)
    (pc : (Machine.ThreadContext.capture y.machine).RIP=Cut.chat.pc) : SiteBoundary l .chat (ds++p) := by
  obtain ⟨walk,g,c,k,u,j,src,prog,path,le,active,_⟩ := pos
  by_cases last : j=k
  · subst j
    have eq := ModeRun.sameEnd path prog.walk.steps
    subst u
    exact chatBoundaryAtCall init.cut src init.state init.normal walk prog.args prog.ret active
  exact (inlineNotChat active (walk.prefix init.normal init.state).2.1.symm (prog.inside src path (by omega)).1.1 pc).elim

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
