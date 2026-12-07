import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Dispatch

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser LinuxUserProofs.VM Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt ScratchDepth.Interior

/-- Route the sampled result through skip, EOS or decoded piece to the limit test. -/
theorem sampleOutput {l ds H}
    (cut : CutState l .chat ds H)
    (pure : PureTransport l ds)
    (printf : Printf l ds)
    (newline : FileCall .newline l ds)
    (flush : FileCall .flush l ds) :
    PositionOutput l ds H := by
  apply SampleOutput.sampleOutputOfScannerPath cut pure printf newline flush
  intro t out m p x phase epoch user facts mem count pieces spent mark run pending eos
  have same : m = x.machine.external := (running_relation mark.agrees run).store
  have apart : Basic.Space.FilesApart m := same ▸ mark.phys.kernel.filesApart
  obtain ⟨op,v,k,c,bs,n,_,walk,file⟩ :=
    SampleOutput.decodeToFile cut facts (same ▸ mark.persistent) apart mem count pieces spent pending eos
  exact ⟨op,v,k,c,bs,n,file,walk.steps,walk.purePath apart⟩

end ProvableZdr.Llama2c.Parts.ChatLoop
