import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerWalk
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionSpan
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeRun

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Cleanup.InstructionFacts
set_option maxHeartbeats 1400000

variable {l : Launch} {ds : List Decision} {H : HeapState} {start y z : VMState} {p : List Decision}

/-- Expiry locality at the proper prefixes of main block 20. -/
def SamplerLocality : Prop := ∀ {g j u}, StepsN Img.image j (samplerSource g) u →
    j<6 → ExpiryLocal Img.code u.cursor.body

theorem samplerLocality : SamplerLocality := fun path short => (samplerBoundedPrefix path short).2

private theorem runPosition (init : SamplerStart l ds H start) (pos : SamplerPosition l ds H start p y)
    (before : ¬Here carry l .sampler y.machine) {i}
    (moved : (linuxUserVM Img.image Img.instrs.knows).step y (.run i)=.next z []) :
    SamplerPosition l ds H start (p++[.run i]) z := by
  have ordinary := (pos.before init before).1
  obtain ⟨walk,g,u,j,src,path,le,active,only⟩ := pos
  by_cases last : j=6
  · subst j
    have done_ := samplerBoundaryAtCall init.cut src init.state init.normal walk path active
    exact (before ((walk.prefix init.normal init.state).2.1 ▸ done_.1)).elim
  obtain ⟨c,_,_,all⟩ := src.enter
  have remaining := Musl.Fmt.Scan.stepsPrefix' path all le
  obtain ⟨next,step⟩ := firstInstruction remaining (by omega)
  obtain ⟨after_,alone⟩ := active.afterRun only step moved
  exact ⟨walk.next before ordinary moved,g,next,j+1,src,path.trans (.succ step (.zero _)),by omega,after_,alone⟩

private theorem triggerPosition (locality : SamplerLocality) (init : SamplerStart l ds H start) (pos : SamplerPosition l ds H start p y)
    (before : ¬Here carry l .sampler y.machine) {f a}
    (moved : (linuxUserVM Img.image Img.instrs.knows).step y (.trigger f a)=.next z []) :
    SamplerPosition l ds H start (p++[.trigger f a]) z := by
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
  have path' := expiredPath path (fun pre lt => locality pre (by omega)) f st dl tm
  have runs : Running (expiredState y f st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
    rw [active.relation.store]; exact active.running.expired ..
  exact ⟨walk.next before ordinary go,e.atState g,_,j,src.expired e arm,path',le,
    ⟨active.agrees.expired f st dl tm,runs⟩,onlyTask_expiredKernel only f st dl tm⟩

private def samplerFacts (locality : SamplerLocality) (init : SamplerStart l ds H start) : SpanFacts l Img.instrs .sampler ds where
  holds := SamplerPosition l ds H start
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

/-- Main's six instructions prepare the 256000-byte request and stop at the
physical malloc entry, with an exact heap and site handoff at that prefix. -/
theorem samplerEnterOfLocality (locality : SamplerLocality) (l : Launch) :
    Leg carry l .tokenizerBack .sampler ∧ SiteInterval l .tokenizerBack (some .sampler) := by
  apply SpanFacts.legAndInterval (G:=Img.instrs) (by decide) (6+armedCount l.initial.external)
  intro ds normal boundary
  obtain ⟨H,x,init,pos,active,alone⟩ := samplerStartAt ds normal boundary
  have at_ := boundary.1.1
  have src := SamplerSource.start init.cut at_
  obtain ⟨c,_,_,steps⟩ := src.enter
  have small := init.cut.kernel.armedBound
  obtain ⟨_,_,_,_,blockPc⟩ := Cut.sampler.linkedBlock
  have pc : Thread.pc Img.image (samplerTarget c)=some Cut.sampler.pc :=
    (Thread.pc_entry Img.image _ rfl).trans blockPc
  refine ⟨samplerFacts locality init,x,6,init.state,⟨.start,pos,_,_,active.agrees,active.running,alone,
    LocalPath.ofPrefixes steps locality,pc⟩,?_⟩
  rw [←init.state]
  omega

theorem samplerEnterWithSites (l : Launch) :
    Leg carry l .tokenizerBack .sampler ∧ SiteInterval l .tokenizerBack (some .sampler) :=
  samplerEnterOfLocality samplerLocality l

namespace Legs

theorem samplerEnter : ∀ l, Leg carry l .tokenizerBack .sampler := fun l => (samplerEnterWithSites l).1

theorem samplerEnterSites : ∀ l, SiteInterval l .tokenizerBack (some .sampler) := fun l => (samplerEnterWithSites l).2

end Legs
end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
