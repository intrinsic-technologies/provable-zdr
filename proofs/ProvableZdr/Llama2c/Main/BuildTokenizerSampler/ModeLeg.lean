import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ModePosition
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionSpan
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeRun

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Cleanup.InstructionFacts

variable {l : Launch} {ds : List Decision} {H : HeapState} {start y z : VMState} {p : List Decision}

private theorem keepModeRun (init : ModeStart l ds H start) (pos : ModePosition l ds H start p y)
    (before : ¬Here carry l .chat y.machine) {i}
    (go : (linuxUserVM Img.image Img.instrs.knows).step y (.run i)=.next z []) :
    ModePosition l ds H start (p++[.run i]) z := by
  have outside := (pos.before init before).1
  obtain ⟨walk,g,c,k,u,j,src,prog,path,le,active,only⟩ := pos
  by_cases last : j=k
  · subst j
    have eq := ModeRun.sameEnd path prog.walk.steps
    subst u
    have done_ := chatBoundaryAtCall init.cut src init.state init.normal walk prog.args prog.ret active
    exact (before ((walk.prefix init.normal init.state).2.1 ▸ done_.1)).elim
  obtain ⟨v,step⟩ := firstInstruction (Musl.Fmt.Scan.stepsPrefix' path prog.walk.steps le) (by omega)
  obtain ⟨active',alone⟩ := active.afterRun only step go
  exact ⟨walk.next before outside go,g,c,k,v,j+1,src,prog,path.trans (.succ step (.zero _)),by omega,active',alone⟩

private theorem keepModeTrigger (init : ModeStart l ds H start) (pos : ModePosition l ds H start p y)
    (before : ¬Here carry l .chat y.machine) {f a}
    (moved : (linuxUserVM Img.image Img.instrs.knows).step y (.trigger f a)=.next z []) :
    ModePosition l ds H start (p++[.trigger f a]) z := by
  have outside := (pos.before init before).1
  obtain ⟨walk,g,c,k,u,j,src,prog,path,le,active,only⟩ := pos
  rcases active.agrees.trigger_every f a with no|⟨opened,st,dl,tm,found,kind,armed,go,_⟩
  · rw [moved] at no; cases no
  rw [go] at moved
  cases moved
  let e : Expiration := ⟨f,st,dl,tm⟩
  have ordinaryFiles := congrArg KernelData.openFiles (stepsN_store path)
  have same : y.machine.external.openFiles=g.external.openFiles :=
    (congrArg KernelData.openFiles active.relation.store).symm.trans ordinaryFiles
  have arm : e.armed g.external := ⟨opened,same ▸ found,kind,armed⟩
  obtain ⟨c',k',new_,le',path'⟩ := prog.expirePrefix src path le e arm
  have runs : Running (expiredState y f st dl tm) l.tid (u.withStore (e.apply u.cursor.store)) := by
    unfold Expiration.apply
    rw [active.relation.store]
    exact active.running.expired ..
  exact ⟨walk.next before outside go,e.atState g,c',k',_,j,src.expired e arm,new_,path',le',
    ⟨active.agrees.expired f st dl tm,runs⟩,onlyTask_expiredKernel only f st dl tm⟩

private def modeFacts (init : ModeStart l ds H start) : SpanFacts l Img.instrs .chat ds where
  holds := ModePosition l ds H start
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
  keepRun := fun h before go => keepModeRun init h before go
  keepSchedule := by
    intro p y h before go
    exact ⟨h.1.next before (h.before init before).1 go,h.2⟩
  keepTrigger := fun h before go => keepModeTrigger init h before go
  endpoint := fun h _ _ pc => h.atPC init pc

/-- The comparison with "generate" fails and the comparison with "chat" succeeds.
All instructions up to the call, including both strcmp returns, fit this budget. -/
theorem modeWithSites (l : Launch) :
    Leg carry l .samplerBack .chat ∧ SiteInterval l .samplerBack (some .chat) := by
  apply SpanFacts.legAndInterval (G:=Img.instrs) (by decide) (79+armedCount l.initial.external)
  intro ds normal boundary
  obtain ⟨H,x,init,pos,active,alone⟩ := modeStartAt ds normal boundary
  have src := ModeSource.start init.cut boundary.1.1
  obtain ⟨c,k,prog⟩ := src.enter
  obtain ⟨_,_,_,_,blockPc⟩ := Cut.chat.linkedBlock
  have pc : Thread.pc Img.image (modeTarget c)=some Cut.chat.pc :=
    (Thread.pc_entry Img.image _ rfl).trans blockPc
  refine ⟨modeFacts init,x,k,init.state,⟨.start,pos,_,_,active.agrees,active.running,alone,
    LocalPath.ofPrefixes prog.walk.steps (fun path short => (prog.inside src path short).2),pc⟩,?_⟩
  rw [←init.state]
  exact Nat.add_le_add prog.bound init.cut.kernel.armedBound

namespace Legs

theorem mode : ∀ l, Leg carry l .samplerBack .chat := fun l => (modeWithSites l).1

theorem modeSites : ∀ l, SiteInterval l .samplerBack (some .chat) := fun l => (modeWithSites l).2

end Legs
end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
