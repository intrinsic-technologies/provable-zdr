import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerEnter
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnMemory

namespace ProvableZdr.Llama2c.Composition.TransformerEnter

open X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs

set_option maxRecDepth 16000

/-- Evaluate the parsed inputs with the kernel store after all accepted timer
    expiries and with the registers captured at the original parsed cut. -/
theorem retime {l ds H s m} (slot : ParsedSlot l ds H s) (history : ReturnStores s.external m) :
    ParsedSlot l ds H {s with external := m} := by
  induction history with
  | start => exact slot
  | expire prev found timer armed tm ih =>
    exact ⟨localsAfterExpiry ih.toMainLocalsMem _ _ _ tm,ih.steps,
      ih.mx,ih.checkpoint,ih.tokenizer,ih.freeFd,ih.unmapped,ih.modelUnmapped,ih.zero,ih.noHeapSinceLaunch,
      ⟨ih.noOutput.sink,ih.noOutput.stdout,ih.noOutput.stderr⟩,ih.settings,ih.unit,
      ih.inodesUnmapped,ih.singleSpace,ih.space⟩

theorem retimedLayout {l s m} (at_ : Cut.parsed.layout l s) (history : ReturnStores s.external m) :
    Cut.parsed.layout l {s with external := m} :=
  ⟨at_.1,at_.2.1,history.words at_.2.2.1,history.words at_.2.2.2⟩

end ProvableZdr.Llama2c.Composition.TransformerEnter
