import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.OrdinaryCut
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerProgram
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionHistory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Keep

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng
open Cleanup.InstructionFacts

set_option maxRecDepth 18000

/-- The ghost entry has received the timer expiries in this prefix. Main's
stack and all typed resources at that entry still refer to the original cut. -/
structure SamplerSource (l : Launch) (ds : List Decision) (H : HeapState) (g : KernelState) : Prop where
  timed : Retimed l ds H g
  object : Tokenized l H g (reg g .rsp)
  vocab : Composition.Word g (reg g .rsp+100) 4 32000

theorem SamplerSource.start {l ds H} (before : CutState l .tokenizerBack ds H)
    (at_ : At l .tokenizerBack (atPrefix l ds)) : SamplerSource l ds H (atPrefix l ds) :=
  ⟨Retimed.start (by decide) before at_,before.extra.1,at_.2.1.1⟩

theorem SamplerSource.expired {l ds H g} (old : SamplerSource l ds H g)
    (e : Expiration) (armed : e.armed g.external) : SamplerSource l ds H (e.atState g) :=
  ⟨old.timed.expired e armed old.object.noFiles,e.tokenized old.object armed,old.vocab⟩

theorem SamplerSource.enter {l ds H g} (src : SamplerSource l ds H g) :
    ∃ c, LegPlans.SamplerArgs (argsOf (Machine.ThreadContext.capture g)) g.external c ∧
      c.ret=0x401240 ∧ StepsN Img.image 6 (samplerSource g) (samplerTarget c) :=
  samplerProgram src.object src.vocab

/-- The receipt history and heap at the public malloc belong to the exact
prefix consumed by the six native instructions and their interleaved turns. -/
theorem samplerBoundaryAtCall {l ds H g x y turns u inside} (cut : CutState l .tokenizerBack ds H)
    (src : SamplerSource l ds H g) (entry : atPrefix l ds=x.machine)
    (normal : (Ladder.trace P l.initial ds).ending=.exhausted) (walk : Travel Img.instrs x inside turns y)
    (run : StepsN Img.image 6 (samplerSource g) u) (active : AtThread l.tid y u) :
    SiteBoundary l .sampler (ds++turns) := by
  obtain ⟨c,args,ret,path⟩ := src.enter
  have eq := Musl.Fmt.Scan.stepsPrefix' run path (Nat.le_refl 6)
  cases eq
  obtain ⟨ex,endpoint,ordinary⟩ := walk.prefix normal entry
  have rel := active.relation
  have before : TokenizerBackSlot l ds H g := ⟨src.object,cut.closed,cut.extra.dataPagesBound⟩
  obtain ⟨slot,layout⟩ := samplerEndpoint before args ret rel
  obtain ⟨e,found,rip⟩ := rel.boundary.rip
  change Img.image.entry "malloc"=some e at found
  have fn : Img.image.entry "malloc"=some ⟨Img.Fn.malloc.fn,Img.place_malloc⟩ := rfl
  cases Option.some.inj (found.symm.trans fn)
  have pc : (Machine.ThreadContext.capture y.machine).RIP=Cut.sampler.pc := rip
  have sp := (rel.boundary.at_knows 4 4
    (by change (4,4)∈entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have stack : c.rsp=reg y.machine .rsp := congrArg (Value.get 64) sp
  have root : word (argsOf (Machine.ThreadContext.capture g)) 4=reg g .rsp := by
    simp only [word,argsOf_get]; rfl
  have base : reg y.machine .rsp+8=reg (atPrefix l ds) .rsp := by
    rw [←stack,args.stack,root,BitVec.sub_add_cancel,src.timed.base]
  have mem : y.machine.external=LegPlans.samplerMem (reg g .rsp) g.external := by
    rw [←rel.store]; exact args.store.trans (congrArg (fun b => LegPlans.samplerMem b g.external) root)
  obtain ⟨W,fr,writes⟩ := samplerWriteSet (reg g .rsp) g.external
  rw [←mem] at fr
  have startLoc := src.object.toMainLocalsMem
  have endLoc := slot.1.toMainLocalsMem
  rw [src.timed.base] at startLoc writes
  rw [base] at endLoc
  have atPC : AtPC l y.machine Cut.sampler.pc :=
    ⟨⟨_,ex,endpoint⟩,active.running.current,active.running.user,pc⟩
  have ready := Reentry.ofRunning Img.instrs rfl active.agrees active.running .sampler pc
  apply mainCallBoundary .sampler cut src.timed ordinary ex
  · exact endpoint ▸ atPC
  · exact endpoint ▸ layout
  · exact endpoint ▸ ready
  · exact ⟨endpoint ▸ slot,ReceiptPagesAt.afterGap cut.extra.dataPagesBound
      (CallLegs.OrdinaryTravel.noReturn ordinary cut.closed.noCrossing)⟩
  · exact startLoc
  · exact endpoint ▸ endLoc
  · exact endpoint ▸ base
  · trivial
  · exact endpoint ▸ fr
  · exact writes

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
