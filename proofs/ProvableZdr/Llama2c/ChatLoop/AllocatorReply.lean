import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Allocators
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AllocatorWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.FreeWrites
import ProvableZdr.Mallocng.ScratchDepth.Interior.MallocInteriorPC
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeInteriorPC

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.CallLegs Calls.AllocatorReplies Mallocng Mallocng.ScratchDepth.Interior

/-- The same invocation transports safe mappings, file bytes, page allocation
    and both pipes, even when the decision only partially changes an address space. -/
def AllocatorPhysical (l : Launch) (entry : List Decision) (start : State Img.image)
    (stack : List (Frame KernelData)) : Prop :=
  PhysicalFacts l start.machine → ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x →
    PhysicalFacts l x.machine

theorem mallocPhysical (rule : KernelState × Decision → Prop) :
    AdmittedProperty "malloc" (mallocSpec rule) AllocatorPhysical := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies src now x inside
  have loc : Main.BuildTokenizerSampler.MallocReach.certificate.InteriorPC l entry start stack :=
    malloc_interiorPC Main.BuildTokenizerSampler.MallocReach.certificate (by decide) rule
      l entry start stack c args t pre enter ag run only floor sockets zombies
  have walk := admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start stack c args t pre enter ag run only floor sockets zombies
  exact interiorFacts Main.BuildTokenizerSampler.WriteForms.mallocWrites walk (fun at_ => (loc at_).1) src inside

theorem freePhysical (rule : KernelState × Decision → Prop) :
    AdmittedProperty "free" (freeSpec rule) AllocatorPhysical := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies src now x inside
  have loc : FreeInteriorPC l entry start stack :=
    free_interiorPC rule l entry start stack c args t pre enter ag run only floor sockets zombies
  have walk := admitted_walk (public_free_satisfies rule) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start stack c args t pre enter ag run only floor sockets zombies
  exact interiorFacts Main.BuildTokenizerSampler.WriteForms.freeWrites walk (fun at_ => (loc at_).1) src inside

theorem mallocAtEntry (rule : KernelState × Decision → Prop) :
    AdmittedReturn "malloc" (mallocSpec rule) (fun l e x st c =>
      Observe.Facts l e x st ∧ NativeReturn l e x st (mallocSpec rule) c ∧ AllocatorPhysical l e x st) := by
  intro l e x st c args t pre enter ag run only floor sockets zombies
  exact ⟨malloc_observedInteriorFacts rule l e x st c args t pre enter ag run only floor sockets zombies,
    malloc_nativeReturn rule l e x st c args t pre enter ag run only floor sockets zombies,
    mallocPhysical rule l e x st c args t pre enter ag run only floor sockets zombies⟩

theorem freeAtEntry (rule : KernelState × Decision → Prop) :
    AdmittedReturn "free" (freeSpec rule) (fun l e x st c =>
      Observe.Facts l e x st ∧ NativeReturn l e x st (freeSpec rule) c ∧ AllocatorPhysical l e x st) := by
  intro l e x st c args t pre enter ag run only floor sockets zombies
  exact ⟨free_observedInteriorFacts rule l e x st c args t pre enter ag run only floor sockets zombies,
    free_nativeReturn rule l e x st c args t pre enter ag run only floor sockets zombies,
    freePhysical rule l e x st c args t pre enter ag run only floor sockets zombies⟩

end ProvableZdr.Llama2c.ChatLoop
