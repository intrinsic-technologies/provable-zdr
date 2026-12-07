import ProvableZdr.Llama2c.Parts.Forward.StackFileApart

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Unread stdin bytes are apart from every touched range. -/
theorem stdinApart :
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
  ∀ i, (field k stdin 8 64).toNat + i < (field k stdin 16 64).toNat →
      ∀ w ∈ touched, Apart k (field k stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2 := by
  intro l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory
    persistent limit nonNull owned visit touched i hi w hw
  apply StackFileApart.dataApart persistent selected.stack owned visit.mainHeap.inv _ hw
  have rep : FileRep k stdin .stdin := memory.stdio.staticIn
  rcases rep.readBounds with ⟨_, zero⟩ | ⟨lo, _, upper⟩
  · rw [zero] at hi
    simp at hi
  · change 0x4177e8 ≤ (field k stdin 8 64).toNat at lo
    change (field k stdin 16 64).toNat ≤ 0x4177e8 + 1024 at upper
    have addr := toNat_add_ofNat (a := field k stdin 8 64)
      (n := i + 1) (by unfold Memory.userLimit; omega) (Nat.lt_succ_self i)
    change 0x416fa0 ≤ (field k stdin 8 64 + BitVec.ofNat 64 i).toNat ∧
      (field k stdin 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ 0x416fa0 + 0x1220
    rw [addr]
    omega

end ProvableZdr.Llama2c.Parts.Forward
