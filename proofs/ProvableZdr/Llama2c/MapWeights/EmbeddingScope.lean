import ProvableZdr.Llama2c.MapWeights.TokenContinuation
import ProvableZdr.Llama2c.MapWeights.EmbeddingInputs
import ProvableZdr.Llama2c.MapWeights.SiteCall

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img.Fn.memory_map_weights

/-- Consume the actual (possibly expired) entry produced by block 3. Its
    second paid receipt and native embedding result share the successor heap. -/
theorem EmbeddingEntry.toCut {l row p tok H s ds q x v m w t b H₀}
    {F : CallerFrame l Img.instrs (RowStop l .weights row)}
    (e : EmbeddingEntry F p tok H s ds q x v m w t) (r : Ready p)
    (cut : CutState l .weights ds H₀) (outer : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (memory : p.outer.mem = (atPrefix l ds).external) (env : p.env = heapEnv l) (tid : p.tid=l.tid)
    (sockets : ∀ id, x.machine.external.socket? id=none) (room : F.expiryBudget ≤ b)
    (next : ∀ {finish y o rs J}, (Ladder.trace P l.initial finish).ending = .exhausted →
      atPrefix l finish=y.machine → F.holds y → Agrees Img.instrs.lifting y →
      Running y l.tid (block 5 (b5 π) o.values o.store s) → OnlyTask y.machine l.tid →
      CallOut p [tok] H .embedding v m w o rs J → HeapAt l finish J →
      MapperPops l ds finish [16,524288000] → heapCallsClosed l finish →
      IndexedToCut l .weightsBack (RowStop l .weights row) finish y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine
      (b+(callsBudget Img.image "malloc" (mallocSpec replyRule) 0+1)) := by
  have inputs := e.embedding.siteInputs r (e.embedding.callPieces r)
  have paidPrefix : [tok].map (fun g : Grant => g.alloc.bytes)=[16] := by
    simp only [List.map_cons,List.map_nil,e.embedding.kind]
    rfl
  apply inputs.toCut r tid cut outer memory e.args e.callee F e.held e.entered e.agrees e.runs e.alone
    sockets e.live e.physical e.heap env (by rw [paidPrefix]; exact e.receipts) e.closed room
  intro finish y o rs J ex state held ag run alone out heap paid closed
  rw [paidPrefix] at paid
  exact next ex state held ag run alone out heap paid closed

end ProvableZdr.Llama2c.MapWeights
