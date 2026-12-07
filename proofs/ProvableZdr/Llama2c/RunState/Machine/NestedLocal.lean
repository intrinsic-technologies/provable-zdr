import ProvableZdr.Llama2c.RunState.Machine.MarkedFront

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Composition.CallLegs Mallocng ScratchDepth.Interior

/-- All fields have positive width and a fitting product. Their first twelve
    user instructions reach exactly the linked nested malloc, even when the
    remaining walk is shifted by an accepted timer expiry. -/
theorem fieldMallocFront (f : Field) (c : HeapCall) (stack : Frames)
    (pre : HeapPre c c.call.args c.call.mem callocScratch (some (Calloc.count c.call)))
    (count : (word c.call.args 7).toNat = f.elements) (width : (word c.call.args 6).toNat = f.width) :
    ∃ args t, Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC)
        (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack) = some t ∧
      LocalExpiry.Walk image 12 (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem stack) t ∧
      Calloc.MallocSite c args := by
  obtain ⟨args,t,enter,path,site⟩ := markedFieldFront f c stack pre count width
  exact ⟨args,t,enter,path.walk,site⟩

end ProvableZdr.Llama2c.RunState.Machine
