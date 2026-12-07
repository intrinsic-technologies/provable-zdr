import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Sampled
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Fault
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Terminal

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt
open LinuxUserProofs.VM Mallocng.ScratchDepth.Interior
open SampleModel

private theorem mapChunk {l ds J visits p x mid dest}
    (first : Chunk .pure l ds J visits mid p x)
    (next : ∀ {q y}, mid q y → dest q y) : Chunk .pure l ds J visits dest p x := by
  obtain ⟨live,here,step⟩ := first
  exact ⟨live,here,fun h => ⟨(step h).1, fun stop go eff => ((step h).2 stop go eff).imp_right next⟩⟩

set_option maxRecDepth 20000

/-- Lift the selected model to its sampled registers, including the terminal fault branch. -/
theorem sampleModel {l ds H}
    (cut : CutState l .chat ds H)
    (pure : PureTransport l ds)
    (model : ChatPositionModelAtPos l (atPrefix l ds))
    (fault : FaultInputAtPos l (atPrefix l ds))
    (expiry : FaultExpiry l) :
    Model l ds H := by
  intro t p x selected
  have src := selected
  obtain ⟨_,_,_,_,_,_,_,_,run,mark⟩ := src
  have same : t.m = x.machine.external := (running_relation mark.agrees run).store
  have apart := same ▸ mark.phys.kernel.filesApart
  by_cases nonnull : QuantBuffersNonNull t.m (mainBase (atPrefix l ds) + 80)
  · obtain ⟨out,store,n,walk,result⟩ := normalResult selected model nonnull
    cases n with
    | zero =>
      have tag {a b} (walk : Walk 0 a b) : a.label = b.label := by cases walk; rfl
      have neq : ForwardSite.label t.site ≠ t.site.label .finish := by cases t.site <;> decide
      exact (neq (tag walk)).elim
    | succ n =>
      apply mapChunk (pure mark.cursor run walk.steps (walk.purePath apart))
      rintro q y ⟨cur,after,time⟩
      exact result.handoff selected cur after time
  · obtain ⟨n,u,pos,walk,labels,cert⟩ := faultResult selected fault nonnull
    cases n with
    | zero => omega
    | succ n =>
      apply bind (pure mark.cursor run walk.steps (walk.purePath apart))
      rintro q y ⟨cur,after,time⟩
      obtain ⟨rs,_,valid⟩ := cur.history
      exact terminal cut expiry cur after (cert time valid) (labels.store _)

end ProvableZdr.Llama2c.Parts.ChatLoop
