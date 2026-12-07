import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerWalk
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionSpan
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeRun

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Cleanup.InstructionFacts
set_option maxHeartbeats 1400000

variable {l : Launch} {ds : List Decision} {H : HeapState} {start y z : VMState} {p : List Decision}

/-- Expiry locality along the physical sequence of main blocks 17, 45 and 19. -/
def TokenizerLocality : Prop := ∀ {l ds H g}, TokenizerSource l ds H g →
  ∀ {j u}, StepsN Img.image j (tokenizerSource g) u → j<10 → ExpiryLocal Img.code u.cursor.body

theorem tokenizerLocality : TokenizerLocality := by
  intro l ds H g src j u pre short
  exact (tokenizerInside src.layout pre short src.timed.kernel.filesApart).2.2

private theorem runPosition (init : TokenizerStart l ds H start) (pos : TokenizerPosition l ds H start p y)
    (before : ¬Here carry l .tokenizer y.machine) {i}
    (moved : (linuxUserVM Img.image Img.instrs.knows).step y (.run i)=.next z []) :
    TokenizerPosition l ds H start (p++[.run i]) z := by
  have ordinary := (pos.before init before).1
  obtain ⟨walk,g,u,j,src,path,le,active,only⟩ := pos
  by_cases last : j=10
  · subst j
    have done_ := tokenizerHandoff init.cut src init.state init.normal walk path active
    exact (before ((walk.prefix init.normal init.state).2.1 ▸ done_.1)).elim
  obtain ⟨c,_,_,all⟩ := tokenizerProgram src.layout src.timed.kernel.filesApart
  have remaining := Musl.Fmt.Scan.stepsPrefix' path all le
  obtain ⟨next,step⟩ := firstInstruction remaining (by omega)
  obtain ⟨after_,alone⟩ := active.afterRun only step moved
  exact ⟨walk.next before ordinary moved,g,next,j+1,src,path.trans (.succ step (.zero _)),by omega,after_,alone⟩

private theorem triggerPosition (locality : TokenizerLocality) (init : TokenizerStart l ds H start) (pos : TokenizerPosition l ds H start p y)
    (before : ¬Here carry l .tokenizer y.machine) {f a}
    (moved : (linuxUserVM Img.image Img.instrs.knows).step y (.trigger f a)=.next z []) :
    TokenizerPosition l ds H start (p++[.trigger f a]) z := by
  have ordinary := (pos.before init before).1
  obtain ⟨walk,g,u,j,src,path,le,active,only⟩ := pos
  rcases active.agrees.trigger_every f a with no|⟨opened,st,dl,tm,found,kind,armed,go,_⟩
  · rw [moved] at no; cases no
  rw [go] at moved
  cases moved
  let e : Expiration := ⟨f,st,dl,tm⟩
  have ordinaryFiles := congrArg KernelData.openFiles (stepsN_store path)
  have same : y.machine.external.openFiles=g.external.openFiles :=
    (congrArg KernelData.openFiles active.relation.store).symm.trans ordinaryFiles
  have arm : e.armed g.external := ⟨opened,same ▸ found,kind,armed⟩
  have path' := expiredPath path (fun pre lt => locality src pre (by omega)) f st dl tm
  have runs : Running (expiredState y f st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
    rw [active.relation.store]; exact active.running.expired ..
  exact ⟨walk.next before ordinary go,e.atState g,_,j,src.expired e arm,path',le,
    ⟨active.agrees.expired f st dl tm,runs⟩,onlyTask_expiredKernel only f st dl tm⟩

private def tokenizerFacts (locality : TokenizerLocality) (init : TokenizerStart l ds H start) : SpanFacts l Img.instrs .tokenizer ds where
  holds := TokenizerPosition l ds H start
  safe h := (h.physical init).1
  network h id event := engine_network_absent id event ((h.physical init).2.2.1 id)
  zombies h := (h.physical init).2.2.2
  outside h before := (h.before init before).1
  sites h before := (h.before init before).2.1
  observe h before := by
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact (h.before init before).2.2
  keepRun := fun h before go => runPosition init h before go
  keepSchedule := by
    intro p y h before go
    exact ⟨h.1.next before (h.before init before).1 go,h.2⟩
  keepTrigger := fun h before go => triggerPosition locality init h before go
  endpoint := fun h _ _ rip => h.atPC init h.1 rip

/-- Main validates the released step count and calls build_tokenizer with the
32000-entry vocabulary and the actual tokenizer object and path. -/
theorem tokenizerEnterOfLocality (locality : TokenizerLocality) (l : Launch) :
    Leg carry l .transformerBack .tokenizer ∧ SiteInterval l .transformerBack (some .tokenizer) := by
  apply SpanFacts.legAndInterval (G:=Img.instrs) (by decide) (10+armedCount l.initial.external)
  intro ds normal boundary
  obtain ⟨H,x,init,pos,active,alone⟩ := tokenizerStartAt ds normal boundary
  have at_ := boundary.1.1
  have src := TokenizerSource.start init.cut at_
  obtain ⟨c,_,_,steps⟩ := tokenizerProgram src.layout src.timed.kernel.filesApart
  have small := init.cut.kernel.armedBound
  obtain ⟨_,_,_,_,blockPc⟩ := Cut.tokenizer.linkedBlock
  have pc : Thread.pc Img.image (tokenizerTarget c)=some Cut.tokenizer.pc :=
    (Thread.pc_entry Img.image _ rfl).trans blockPc
  refine ⟨tokenizerFacts locality init,x,10,init.state,⟨.start,pos,_,_,active.agrees,active.running,alone,
    LocalPath.ofPrefixes steps (locality src),pc⟩,?_⟩
  rw [←init.state]
  omega

theorem tokenizerEnterWithSites (l : Launch) :
    Leg carry l .transformerBack .tokenizer ∧ SiteInterval l .transformerBack (some .tokenizer) :=
  tokenizerEnterOfLocality tokenizerLocality l

namespace Legs

theorem tokenizerEnter : ∀ l, Leg carry l .transformerBack .tokenizer := fun l => (tokenizerEnterWithSites l).1

theorem tokenizerEnterSites : ∀ l, SiteInterval l .transformerBack (some .tokenizer) := fun l => (tokenizerEnterWithSites l).2

end Legs
end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
