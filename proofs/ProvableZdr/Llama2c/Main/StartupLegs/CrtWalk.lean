import ProvableZdr.Llama2c.Main.StartupLegs.MainCut
import ProvableZdr.Llama2c.Main.StartupLegs.InitWalk
import ProvableZdr.Llama2c.Main.StartupLegs.Composition

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Spec Concrete CallLegs
open Mallocng.ScratchDepth.Interior

private theorem afterRanked (l : Launch) : RankedWalk l .main (SpanState l .main afterNames) := by
  apply scopedUntilOfRun afterTable
  · intro f member
    rcases List.mem_append.mp member with before | ctor
    · rcases List.mem_append.mp before with init | boot
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ init))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ boot))
    · exact List.mem_append_left _ (List.mem_append_right _ ctor)
  · intro x t ag run member phys i y go
    apply observedRun
    rcases List.mem_append.mp member with before | ctor
    · rcases List.mem_append.mp before with init | boot
      · exact Instruction.initAllowed ag run init phys.heapSys go
      · apply Instruction.crtAllowed ag run
        simp only [Boot.prefixNames,List.mem_cons,List.not_mem_nil,or_false] at boot ⊢
        grind only
    · exact Instruction.constructorAllowed ag run ctor

private theorem beginConstructor {l ds} (h : InitEnd l ds) :
    ∃ n ≤ 57+armedCount l.initial.external, SpanState l .main afterNames ds n := by
  obtain ⟨c,x,t,rs,point,user,original,⟨o,ret,init⟩,diff⟩ := h
  have scope : Scope.inside original := by obtain ⟨_,_,rfl⟩ := diff; exact user.scope
  have block := Locality.initTable.cursor (runningRel user.agrees user.running).boundary user.scope.1
  have local_ : ExpiryLocal Img.code original.cursor.body := by obtain ⟨_,_,rfl⟩ := diff; exact block
  obtain ⟨k,times,real⟩ := diff.returnedStore local_ ret
  have status := returnStatus user.agrees user.running real user.caller user.scope
  have controls : fswES (o.values[48].get 16) = 0 := by
    change o.values[48].get 16 = fswRest x.machine.FP87_Status at status
    rw [status,fswES_fswRest,point.es]
  obtain ⟨_,_,_,empty,_⟩ := real
  obtain ⟨y,same,ay,run⟩ := restore user.agrees user.running empty user.caller
  have framed : Shifted (original.withStack (initFrames Boot.frames)) (t.withStack (initFrames Boot.frames)) := by
    obtain ⟨store,hist,rfl⟩ := diff
    exact ⟨store,hist,rfl⟩
  obtain ⟨d,n,bound,main,path⟩ := constructorPath point.input init ret scope
  obtain ⟨last,steps,shift⟩ := pathAtShift path ay run framed
  let post : SpanPost l .main ds := ⟨Shifted (ProvableZdr.Llama2c.Main.Startup.mainThread d),
    fun {_ _ _ _ _} tm done_ found target armed => done_.afterTimer tm found target armed,
    fun prefix_ state physical ag running done_ =>
      reachedMain point.input init main controls done_ (point.trace.ordinary prefix_) state physical ag running⟩
  have start : SpanState l .main afterNames ds (n+armedCount y.machine.external) :=
    ⟨ds,[],post,y,_,last,n,(List.append_nil _).symm,OutsidePrefix.start point.trace.exhausted,same.trans point.state,
      same ▸ point.physical,ay,run,same ▸ user.only,steps,shift,rfl⟩
  exact ⟨_,Nat.add_le_add bound (same ▸ point.physical.kernel.armedBound),start⟩

/-- CRT execution from the actual ELF entry, with the launch facts and the
    two TLS task updates supplied by their concrete kernel proofs. -/
theorem crtOfStartup (l : Launch) (K : TaskTransport l) :
    Leg carry l .elf .main ∧ SiteInterval l .elf (some .main) := by
  let reserve := 57+armedCount l.initial.external
  let mid := initBudget+armedCount l.initial.external+reserve
  have rest := (initializerRanked l K).thenWalk (afterRanked l) reserve (fun _ => beginConstructor)
  have all_ := (bootRanked l).thenWalk rest mid (by
    intro ds h
    obtain ⟨n,cap,start⟩ := beginInit h
    exact ⟨n+reserve,Nat.add_le_add_right cap _,.inl ⟨n,start,rfl⟩⟩)
  apply RankedWalk.legAndInterval all_ (by decide) (22+armedCount l.initial.external+mid)
  intro ds h ex
  obtain ⟨H,cut⟩ := h.2
  obtain rfl : ds = [] := cut.extra
  obtain ⟨n,cap,start⟩ := startBoot l h.1
  exact ⟨n+mid,Nat.add_le_add_right cap _,.inl ⟨n,start,rfl⟩⟩

end ProvableZdr.Llama2c.Composition.Startup
