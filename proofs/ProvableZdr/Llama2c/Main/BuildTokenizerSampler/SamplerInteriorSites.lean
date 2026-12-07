import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerAlias
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerPhysicalWalk

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition Concrete CallLegs Mallocng
open ScratchDepth.Interior

private theorem mallocFunc : Img.image.func "malloc"=some (Img.Fn.malloc.ir Img.place_malloc) :=
  X86Proofs.VM.Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.malloc.fn,Img.place_malloc⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="malloc")) rfl

private theorem wrapperArg {s : KernelState} {v : Regs} {m stack t}
    (entered : Thread.enterFn Img.image "malloc" v m stack=some t)
    (rel : ThreadRel Img.instrs 0 (t.withStore s.external) s) :
    reg s .rdi=word v 7 := by
  rw [Thread.enterFn_of_func mallocFunc] at entered
  cases entered
  have arg := rel.boundary.at_knows 7 7 (by
    change (7,7) ∈ entryMap (Img.Fn.malloc.live 0)
    decide +kernel)
  exact (congrArg (Value.get 64) arg.2).symm

/-- Instantiate D's closure and post-jump wrapper certificate on the exact
native entry selected by main, using the RDI and caller stack of this prefix. -/
theorem samplerReach {l ds H start t}
    (here : Here carry l .sampler (atPrefix l ds)) (cut : CutState l .sampler ds H)
    (state : atPrefix l ds=start.machine)
    (entered : Thread.enterFn Img.image "malloc" (samplerMappedCall l H start.machine).call.args
      start.machine.external samplerStack=some t) (ag : Agrees Img.instrs.lifting start)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid) :
    MallocReach.certificate.InteriorPC l ds start samplerStack ∧
    WrapperIdentity 0x40639d l ds start samplerStack ∧
    ∀ {now x}, AllocatorInterior l Img.instrs ds start samplerStack now x →
      (atPrefix l now).RIP=0x40639d → reg (atPrefix l now) .rdi=reg (atPrefix l ds) .rdi := by
  have wrapper : WrapperIdentity 0x40639d l ds start samplerStack :=
    samplerAdmitted here cut state entered ag run only (MallocReach.wrapperIdentity _)
  refine ⟨samplerAdmitted here cut state entered ag run only (MallocReach.interiorPC _),wrapper,?_⟩
  intro now x inside pc
  have active := (wrapperBeforeRun inside ag run only (wrapper inside pc).history).2
  obtain ⟨_,_,_,_,states⟩ := samplerPhysicalWalk cut ⟨here,H,cut⟩ state entered ag run only
  have actual := wrapperArg entered (running_relation ((states inside).1.environment.1) active)
  rw [inside.physical.2,state]
  exact actual.trans (heapCallAt_rdi l H start.machine)

/-- At an ordinary instruction or a pending syscall the physical PC gives
both site obligations immediately. At a repeated malloc entry, replay the
original receipt histories and charge the 256000-byte request in its RDI. -/
theorem samplerInteriorSites {l ds p H start x}
    (here : Here carry l .sampler (atPrefix l ds)) (cut : CutState l .sampler ds H)
    (reach : MallocReach.certificate.InteriorPC l ds start samplerStack)
    (identity : WrapperIdentity 0x40639d l ds start samplerStack)
    (request : ∀ {now y}, AllocatorInterior l Img.instrs ds start samplerStack now y →
      (atPrefix l now).RIP=0x40639d → reg (atPrefix l now) .rdi=reg (atPrefix l ds) .rdi)
    (bound : AllocatorStackBound l Img.instrs ds start samplerStack)
    (inside : AllocatorInterior l Img.instrs ds start samplerStack (ds++p) x)
    (safe : Safe l.initial x.machine l.tid l.ports) : SiteFacts l (ds++p) := by
  rcases MallocReach.classify reach inside with ⟨t,run,fn,rip⟩ | away
  · have wrapper := identity inside rip
    have time := wrapper.timers
    have at_ : At l .sampler (atPrefix l (ds++p)) := by
      exact ⟨⟨⟨ds++p,inside.physical.1,rfl⟩,inside.physical.2 ▸ run.current,inside.physical.2 ▸ run.user,rip⟩,
        ⟨wrapper.word _ here.1.2.1.1,(request inside rip).trans here.1.2.1.2⟩,inside.physical.2 ▸ safe⟩
    have gap := samplerGapInside cut.closed inside bound (samplerStackLimits cut.extra.1).2 (by
      intro sub lower upper pub
      obtain ⟨z,pre⟩ := samplerInteriorPrefix inside lower upper
      rcases MallocReach.classify reach pre with ⟨_,_,_,atWrapper⟩|notPublic
      · exact (identity pre atWrapper).rsp
      · exact (MallocReach.noPublic notPublic pub).elim)
    have current : (atPrefix l (ds++p)).external.currentProcess?=(atPrefix l ds).external.currentProcess? := by
      have same := congrArg KernelData.currentProcess? (timers_rest time)
      exact same
    exact samplerSiteAgain cut at_ gap time (fun proc lim selected h =>
      cut.kernel.dataLimit.soft (current ▸ selected) h)
  · exact MallocReach.ordinarySites away

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
