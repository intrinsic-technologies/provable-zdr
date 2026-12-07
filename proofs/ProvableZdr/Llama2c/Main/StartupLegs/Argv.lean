import ProvableZdr.Llama2c.Main.StartupLegs.MainHeap
import ProvableZdr.Llama2c.Main.StartupLegs.LaunchMappings
import ProvableZdr.Llama2c.Main.StartupLegs.ParserMemory

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main Spec Concrete CallLegs

private theorem finishParser {l ds H} (a : Parsing l ds H)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 a.call.rsp 32712 56)
    (zero : (Memory.space l.initial.external).mappingAt? 0 = none)
    (anon : ∀ x mp pg, (Memory.space l.initial.external).mappingAt? x = some mp →
      mp.kind.filePage? = some pg → False) {turns x t}
    (prefix_ : OutsidePrefix l ds turns) (state : x.machine = atPrefix l (ds ++ turns))
    (physical : Physical l x.machine) (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (ended : a.completed t) : SiteBoundary l .parsed (ds++turns) := by
  obtain ⟨w,m,k,parsed,times,rfl⟩ := ended
  have store : k = x.machine.external := (ProvableZdr.Llama2c.Main.Startup.Status.runningRel ag run).store
  have regs := parsedLayout (l:=l) a.geometry a.ready parsed times ag run a.fs a.df
  rw [store] at times
  have nominal := a.memory parsed x.machine regs prefix_ layout zero anon
  have memory : ParsedMemory l (ds++turns) H x.machine := nominal.atActual x.machine times
  have saved := a.savedAt parsed x.machine state times regs.stack
  have r := Reentry.ofRunning Img.instrs rfl ag run .parsed regs.rip
  have pos : AtPC l x.machine Cut.parsed.pc :=
    ⟨⟨ds++turns,prefix_.exhausted,state.symm⟩,run.current,run.user,regs.rip⟩
  have atCut : At l .parsed x.machine := ⟨pos,regs.layout,physical.safe⟩
  obtain ⟨fixed,k,history⟩ := a.cut.heap.history
  have paid := history.travel turns (OrdinaryTravel.noReturn prefix_.noEntry a.cut.closed.noCrossing)
  have closed := a.cut.closed.travel (List.prefix_append ds turns) prefix_.noEntry
  have cut : CutState l .parsed (ds++turns) H :=
    ⟨a.cut.launch,⟨state ▸ memory.slot.heap.inv,a.cut.heap.base,fixed,k,paid⟩,closed,a.cut.budget,
      state ▸ memory.stdio,state ▸ physical.kernel,state ▸ r,saved,state ▸ memory.shutdown,
      fun _ => state ▸ memory.tid,fun _ cold => state ▸ BuildTokenizerSampler.auxvAtMain memory.slot.toMainLocalsMem cold,
      state ▸ memory.slot⟩
  exact ⟨⟨state ▸ atCut,⟨ds++turns,H,prefix_.exhausted,rfl,cut⟩,
    state ▸ physical.pipes,state ▸ memory.stdio.budget⟩,H,cut⟩

/-- Start the concrete argv walk using libc's actual call at the main cut. -/
theorem argvOfLaunch (l : Launch)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (reg l.initial .rsp-56) 32712 56)
    (zero : (Memory.space l.initial.external).mappingAt? 0 = none)
    (anon : ∀ x mp pg, (Memory.space l.initial.external).mappingAt? x = some mp →
      mp.kind.filePage? = some pg → False) :
    Leg carry l .main .parsed ∧ SiteInterval l .main (some .parsed) := by
  apply (parserRanked l).legAndInterval (a:=.main) (by decide) (678+armedCount l.initial.external)
  rintro ds ⟨here,H,cut⟩ exhausted
  have slot : MainSlot l ds H (atPrefix l ds) := cut.extra
  obtain ⟨d,x,t,ptr,state,ag,run,entry,g,argc,sp,align,df,fs,controls⟩ := slot.activation
  let a : Parsing l ds H := ⟨d,x,t,ptr,cut,here,state,ag,run,entry,g,argc,sp,align,df,fs,controls⟩
  exact a.span exhausted (finishParser a (sp ▸ layout) zero anon)

/-- All twelve frozen argv entries reach main's parsed cut on this launch. -/
theorem argv (l : Launch) : Leg carry l .main .parsed :=
  (argvOfLaunch l (mainStdioLayout l) (nullUnmappedAtLaunch l) (noFilePagesAtLaunch l)).1

/-- The parser visits no allocator or exit site before this exact handoff. -/
theorem argvSites (l : Launch) : SiteInterval l .main (some .parsed) :=
  (argvOfLaunch l (mainStdioLayout l) (nullUnmappedAtLaunch l) (noFilePagesAtLaunch l)).2

end ProvableZdr.Llama2c.Composition.Startup
