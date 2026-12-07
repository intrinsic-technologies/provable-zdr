import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior
import ProvableZdr.Llama2c.RunState.Machine.CallocWrites
import ProvableZdr.Llama2c.RunState.Machine.FieldInterior

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Composition.CallLegs
open Mallocng ScratchDepth.Interior

theorem linkedFieldRuntime :
    AdmittedReturn "calloc" (callocSpec replyRule) (FieldRuntime CallocReach.certificate) :=
  fieldRuntime CallocReach.certificate (by decide +kernel)

/-- At every exhausted interior prefix, including the nested malloc, preserve
    the model's file pages, the two pipes, and the frozen safety clauses. -/
theorem FieldRuntime.physical {l entry start stack c now x}
    (runtime : FieldRuntime CallocReach.certificate l entry start stack c)
    (source : Calls.AllocatorReplies.PhysicalFacts l start.machine)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) : Calls.AllocatorReplies.PhysicalFacts l x.machine :=
  Calls.AllocatorReplies.interiorFacts callocWrites runtime.walk (fun h => (runtime.pc h).1) source inside

end ProvableZdr.Llama2c.RunState.Machine
