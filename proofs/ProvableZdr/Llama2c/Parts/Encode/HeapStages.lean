import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Assembly
import ProvableZdr.Llama2c.Parts.Encode.EncodeCode
import ProvableZdr.Llama2c.Parts.Encode.EncodeSearchCode
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall
import ProvableZdr.Llama2c.Parts.Encode.IndexInstallPath
import ProvableZdr.Llama2c.Parts.Encode.EncodeLookupPath
import ProvableZdr.Llama2c.Parts.Encode.ScratchSeedPath
import ProvableZdr.Llama2c.Parts.Encode.ScratchInputPath
import ProvableZdr.Llama2c.Parts.Encode.PairCoreCode
import ProvableZdr.Llama2c.Parts.Encode.PairHelperCode
import ProvableZdr.Llama2c.Parts.Encode.StringWritePath
import ProvableZdr.Llama2c.Parts.Encode.PairSetupPath
import ProvableZdr.Llama2c.Parts.Encode.PairEmitPath
import ProvableZdr.Llama2c.Parts.Encode.PairFormatPath
import ProvableZdr.Llama2c.Parts.Encode.ScratchMergePath
import ProvableZdr.Llama2c.Parts.Encode.EncodeTransport
import ProvableZdr.Llama2c.Parts.Encode.SelectEncodeMalloc
import ProvableZdr.Llama2c.Parts.Encode.DispatchEncodeMalloc
import ProvableZdr.Llama2c.Parts.Encode.InvokeEncodeHeap
import ProvableZdr.Llama2c.Parts.Encode.EncodeFaultLeg
import ProvableZdr.Llama2c.Parts.Encode.IndexReturnRoute
import ProvableZdr.Llama2c.Parts.Encode.ScratchReturnRoute
import ProvableZdr.Llama2c.Parts.Encode.InstalledTimersCarry
import ProvableZdr.Llama2c.Parts.Encode.ReleaseTimersCarry
import ProvableZdr.Llama2c.Parts.Encode.DispatchScratchFree
import ProvableZdr.Llama2c.Parts.Encode.FinishScratchFree

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

theorem encodeHeapStages {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) (pureLocal : ChatPureLocal)
    (alloc : AllocSlice l ds H) (encode : ChatEncodeConcreteFacts l ds) (expiry : FaultExpiry l) :
    Dispatch l ds H ∧ Invoke l ds H ∧ Transport l ds H ∧ FaultLeg l ds H := by
  have travel : Transport l ds H := encodeTransport cut pureLocal
  exact ⟨dispatchEncodeMalloc (selectEncodeMalloc cut here encode) travel encodeCode,
    invokeEncodeHeap cut alloc, travel, encodeFaultLeg cut pureLocal expiry⟩

theorem encodeIndexRoute : IndexRoute :=
  indexReturnRoute encodeCode
    (indexInstallPath encodeCode (encodeSortCall encodeSortCode encodeSearchCode))

theorem encodeScratchRoute : ScratchRoute := by
  have lookup : LookupPath := encodeLookupPath encodeCode encodeSearchCode
  have write : StringWrite := stringWritePath pairHelperCode
  have setup : FormatSetup := pairSetupPath pairCoreCode pairHelperCode
  have emit : FormatEmit := pairEmitPath pairCoreCode pairHelperCode write
  have format : FormatPath := pairFormatPath encodeCode pairHelperCode setup emit write
  intro l ds H v J o ctx after
  exact scratchReturnRoute encodeCode (scratchSeedPath encodeCode lookup)
    (scratchInputPath encodeCode lookup) (scratchMergePath encodeCode lookup format) ctx after

end ProvableZdr.Llama2c.Parts.Encode
