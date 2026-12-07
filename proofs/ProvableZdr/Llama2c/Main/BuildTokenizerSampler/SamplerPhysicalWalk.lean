import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerBody
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerDecisions

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open ScratchDepth.Interior

private theorem mallocWalk (rule : KernelState × Decision → Prop) :
    AdmittedProperty "malloc" (mallocSpec rule) Walked :=
  admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ pre => ⟨pre.1.sys.ready.quiet,pre.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ post => post.1⟩) (fun _ _ _ _ h => h.elim)

/-- Retain D's actual native suffix at each physical decision. It exposes the
pending syscall's observation and the current lifted function inside malloc. -/
theorem samplerPhysicalWalk {l ds H start t}
    (cut : CutState l .sampler ds H) (here : SiteBoundary l .sampler ds)
    (state : atPrefix l ds=start.machine)
    (ent : Thread.enterFn Img.image "malloc" (samplerMappedCall l H start.machine).call.args
      start.machine.external samplerStack=some t)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid) :
    Walked l ds start samplerStack :=
  samplerAdmitted here.1 cut state ent ag run only (mallocWalk _)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
