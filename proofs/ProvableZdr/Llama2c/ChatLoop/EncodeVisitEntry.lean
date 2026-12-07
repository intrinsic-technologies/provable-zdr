import ProvableZdr.Llama2c.ChatLoop.ChatLedgerReserve
import ProvableZdr.Llama2c.ChatLoop.EncodeVisitReserve
import ProvableZdr.Llama2c.ChatLoop.Alloc.Game
import ProvableZdr.Llama2c.Calls.Room.Prefix

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng

/-- Initialize the loop reserve in the actual heap returned by malloc(4608),
    after the prologue saves the return value into the tokens slot. -/
theorem encodeReserve.atFirstGuide {l ds H} (cut : CutState l .chat ds H)
    {c : Call} (mem : c.mem = (atPrefix l ds).external)
    {E tp ck rest tid o J rs v rule}
    (guide : Alloc.AtGuide c E H tp ck rest tid o J rs v rule) :
    encodeReserve (atPrefix l ds) 0 (Alloc.bufferSaved c o) J := by
  have charged : J.dataPages ≤ H.dataPages + Budget.need 4608 := guide.heap.charge.1
  have process : (Alloc.bufferSaved c o).currentProcess? = (atPrefix l ds).external.currentProcess? :=
    (Calls.Room.storeProcess _ _ _).trans (guide.heap.frame.kernel.currentProcess.trans
      ((Calls.Room.writesProcess (Alloc.frame c)).trans (congrArg KernelData.currentProcess? mem)))
  have room := chatCutAllocationReserve cut
  have left : DataRoom (Alloc.bufferSaved c o) J (Budget.need 512000 + 512 * Budget.need 57) :=
    Budget.residualRoom (H := H) (cap := Budget.need 4608)
      (by simpa only [Nat.add_assoc] using room) process guide.heap.dataBase charged
  unfold encodeReserve encodeReserveAt
  split
  · exact left
  · intro proc lim cur found
    have cap := left proc lim cur found
    dsimp only [Nat.sub_zero, Nat.zero_add]
    omega

end ProvableZdr.Llama2c.ChatLoop
