import ProvableZdr.Llama2c.Main.StartupLegs.ConstructorPath
import ProvableZdr.Llama2c.Main.StartupLegs.MainMemory
import ProvableZdr.Llama2c.Main.StartupLegs.MainStreams
import ProvableZdr.Llama2c.Main.StartupLegs.Banks
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Spec Concrete CallLegs
open Mallocng.ScratchDepth.Interior

private theorem mainRetimed {s o args m k} (h : MainInput s o ⟨args,m⟩) (history : TimersExpired m k) :
    MainInput s o ⟨args,k⟩ := by
  induction history with
  | refl => exact h
  | @expire k k' file opened st dl tm found target armed _ ih =>
    apply ih
    obtain ⟨ptr,g⟩ := h.geometry
    let z := expiredKernel k file st dl tm
    have view : Memory.space z = Memory.space k := rfl
    have argv : Argv.LaunchArgs z (Boot.initialRsp s) ptr :=
      ⟨g.args.argc,g.args.range,g.args.slot,g.args.last,fun i =>
        ⟨(g.args.strings i).1,(g.args.strings i).2.1,(g.args.strings i).2.2⟩,g.args.pathLimit⟩
    have lit : Argv.Literals z := ⟨g.literals.jump,g.literals.unit,g.literals.bits,g.literals.emin⟩
    obtain ⟨n,xs,early,late⟩ := h.memory
    exact ⟨⟨ptr,argv,g.vector,g.upper,g.lower,g.injective.of_space view,lit,g.frame.ofSpace view,
      g.scratch.ofSpace view⟩,h.argc,h.argv,h.envp,h.rsp,h.aligned,h.pc,
      ⟨n,xs,early,late.appendExpiry tm found target armed⟩,h.df,h.fs,h.status,h.controls⟩

/-- Assemble the main cut on the actual VM reached after CRT, including
    all pre-entry expiries, the saved return word, and the cold heap receipt. -/
theorem reachedMain {l : Launch} {c o rs d ds x t}
    (cfg : Input l.initial c) (init : Initialized l.initial c o rs) (nominal : MainInput l.initial o d)
    (control : fswES (o.values[48].get 16) = 0) (shift : Shifted (ProvableZdr.Llama2c.Main.Startup.mainThread d) t)
    (tr : InitTrace l ds) (state : x.machine = atPrefix l ds) (physical : Physical l x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) : SiteBoundary l .main ds := by
  obtain ⟨k,times,rfl⟩ := shift
  let actual : Call := ⟨d.args,k⟩
  have main : MainInput l.initial o actual := mainRetimed nominal times
  have real : Running x l.tid (ProvableZdr.Llama2c.Main.Startup.mainThread actual) := run
  have entry := mainEntered actual
  have store : actual.mem = x.machine.external := (runningRel ag real).store
  have bank := mainRegisters ag real entry
  have rsp : actual.rsp = reg x.machine .rsp :=
    (congrArg (Value.get 64) (bank ⟨4,by decide⟩ (by decide))).trans (by simp only [argsOf_get]; rfl)
  have argc : reg x.machine .rdi = 12 :=
    (show word actual.args 7 = reg x.machine .rdi from
      (congrArg (Value.get 64) (bank ⟨7,by decide⟩ (by decide))).trans (by simp only [argsOf_get]; rfl)).symm.trans main.argc
  obtain ⟨ptr,g⟩ := main.geometry
  have heap := mainHeapHereOf cfg init main (store ▸ physical.heapSys)
  have sources := mainOrigins cfg init main
  have queue (id) : Llama2c.pipeBytes x.machine id = Llama2c.pipeBytes l.initial id := by
    unfold Llama2c.pipeBytes KernelData.pipe?
    rw [←store,sources.pipes]
  obtain ⟨stdio,before,pristine⟩ := mainStreams cfg init main store.symm physical.pipes queue
  have zero := pristine.output
  have quiet : NoOutputYet l x.machine := ⟨List.length_eq_zero_iff.mp (by omega),by omega,by omega⟩
  have slots : MainSlot l ds (firstHeap l) x.machine := by
    have sent := main.promptEnds cfg init
    have launch := stackSentinelsAtLaunch l
    exact ⟨⟨actual,x,_,ptr,rfl,ag,real,entry,g,main.argc,main.rsp,main.aligned,main.df,
      congrArg (Value.get 64) main.fs,main.controls control⟩,store ▸ heap,tr.noHeap,physical.space,physical.single,
      store ▸ mainFreeFd cfg init main,store ▸ sources.settings,before,pristine,quiet,
      store ▸ ⟨sent.1.trans launch.1,sent.2.trans launch.2⟩⟩
  have rd := g.frame.readAt 976 8 (by decide) (by decide)
  have addr : Argv.sp actual-8+BitVec.ofNat 64 976 = actual.rsp := by unfold Argv.sp; bv_omega
  rw [addr,store] at rd
  have bound := argvLimit g
  have upper := g.upper
  have word_ : Word x.machine (reg x.machine .rsp) 8 0x405ef3 := by
    rw [←rsp]
    exact BuildTokenizerSampler.wordOfLoad (v:=(0x405ef3 : BitVec 64)) rd (by decide) (by omega) (store ▸ main.pc)
  have rip : x.machine.RIP = Cut.main.pc := Option.some.inj ((Instruction.fetch ag real).1.symm.trans (by rfl))
  have pos : AtPC l x.machine Cut.main.pc := ⟨⟨ds,tr.exhausted,state.symm⟩,run.current,run.user,rip⟩
  have start := OrdinaryTravel.outsideAtStart l
  have paid := Receipts.travel (Receipts.start (l:=l)) ds (OrdinaryTravel.noReturn tr.noHeap start.noCrossing)
  have cut : CutState l .main ds (firstHeap l) :=
    ⟨launchFacts l,⟨state ▸ slots.heapHere.inv,rfl,[],0,paid⟩,start.travel List.nil_prefix tr.noHeap,rfl,
      state ▸ stdio,state ▸ physical.kernel,state ▸ Reentry.ofRunning Img.instrs rfl ag real .main rip,
      (show Word (atPrefix l ds) (reg (atPrefix l ds) .rsp) 8 0x405ef3 from state ▸ word_),state ▸ store ▸ mainShutdown cfg init main (store ▸ physical.space),
      fun _ => state ▸ store ▸ main.shutdownTid (startupLaunch l).loaded cfg init,
      fun _ cold => state ▸ mainAux slots.heapHere cold,state ▸ slots⟩
  have at_ : At l .main x.machine := ⟨pos,⟨argc,word_⟩,physical.safe⟩
  exact ⟨⟨state ▸ at_,⟨ds,firstHeap l,tr.exhausted,rfl,cut⟩,state ▸ physical.pipes,state ▸ stdio.budget⟩,_,cut⟩

end ProvableZdr.Llama2c.Composition.Startup
