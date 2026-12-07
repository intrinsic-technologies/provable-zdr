import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward.KeepPersistent.Transport

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Preserving bytes outside the write set retains ChatPersistent and the visit's heap facts. -/
theorem keepPersistent :
  ∀ (l : Launch)
    (ds : List Decision)
    (H₀ : HeapState)
    (cut : CutState l .chat ds H₀)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (tokens : BitVec 64)
    (site : Compute.Greedy.Site)
    (pos : Nat)
    (fresh : Bool)
    (regs : Regs)
    (k : KernelData)
    (H : HeapState)
    (phase : ChatInputPhase)
    (epoch : KernelData)
    (user : List UInt8)
    (selected : Loop.Selected (⟨chatCaller (atPrefix l ds), tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩ : Loop.Context) site pos fresh regs k)
    (memory : Loop.PipeMemoryAt l (⟨chatCaller (atPrefix l ds), tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩ : Loop.Context) k H phase epoch user)
    (persistent : ChatPersistent l (atPrefix l ds) k)
    (limit : pos < 512)
    (nonNull : QuantBuffersNonNull k (mainBase (atPrefix l ds) + 80))
    (owned : Parts.Forward.RunBuffersOwned (atPrefix l ds) k H)
    (visit : ChatVisitHeap l (atPrefix l ds) k H),
  let touched := [(word regs 4 - 8, 8)] ++ (Parts.Forward.positionWrites (atPrefix l ds) regs k)
  ∀ store, KeptBytes k store touched →
    ChatPersistent l (atPrefix l ds) store ∧ ChatVisitHeap l (atPrefix l ds) store H := by
  intro l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory
    persistent limit nonNull owned visit touched store kept
  exact KeepPersistent.transport persistent selected.stack owned visit kept

end ProvableZdr.Llama2c.Parts.Forward
