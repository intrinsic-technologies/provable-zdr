import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

namespace StackFileApart

/-- Each touched stack slot lies above static data. Each touched run buffer
    belongs to the heap, whose regions exclude the image data segment. -/
theorem dataApart {l entry regs k H} (p : ChatPersistent l entry k)
    (stack : word regs 4 = Alloc.sp (chatCaller entry))
    (owned : Parts.Forward.RunBuffersOwned entry k H) (inv : HeapInv (heapEnv l) k H)
    {a : Ptr} {n : Nat} (inside : Within (a, n) (0x416fa0, 0x1220))
    {w : Range} (hw : w ∈ [(word regs 4 - 8, 8)] ++ Parts.Forward.positionWrites entry regs k) :
    Apart k a n w.1 w.2 := by
  obtain ⟨lo, hi⟩ := inside
  change a.toNat + n ≤ 0x416fa0 + 0x1220 at hi
  have low : a.toNat + n ≤ 0x419000 := by omega
  have sp := stack.trans (chatCaller_sp_eq entry)
  simp only [List.singleton_append, Parts.Forward.positionWrites, List.mem_cons, List.mem_map] at hw
  rcases hw with rfl | rfl | ⟨f, _, rfl⟩
  · apply p.apartFromStatic low
    apply (p.belowChatSp_facts (k := 3360) (by decide) (by decide) (by dsimp only; decide) ?_).2.2.2
    change word regs 4 - 8 = _
    rw [sp]
    bv_omega
  · apply p.apartFromStatic low
    apply (p.belowChatSp_facts (k := 3848) (by decide) (by decide) (by dsimp only; decide) ?_).2.2.2
    change word regs 4 - 496 = _
    rw [sp]
    bv_omega
  · have alloc := (owned f).2
    have foreign : FileHeap.Foreign (heapEnv l) a n :=
      ⟨(0x416fa0, 0x1220), p.layout.dataSeg, lo, hi⟩
    exact p.window.injective.apart (Nat.le_trans low (by decide)) (FileHeap.allocationAccess inv alloc).1.1
      (Llama2c.Calls.alloc_foreign inv alloc foreign).symm

end StackFileApart

/-- Stack and file extents are apart from touched ranges. -/
theorem stackApart :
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
  Musl.Stdio.StackApart k [] touched := by
  intro l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory
    persistent limit nonNull owned visit touched
  constructor
  · intro r hr w hw
    have cells : ∀ r ∈ Refill.globalWords, Within (r.1, r.2 / 8) (0x416fa0, 0x1220) := by
      unfold Within
      decide +kernel
    exact StackFileApart.dataApart persistent selected.stack owned visit.mainHeap.inv (cells r hr) hw
  · intro a ha w hw
    apply StackFileApart.dataApart persistent selected.stack owned visit.mainHeap.inv _ hw
    rcases ha with rfl | rfl | rfl | ⟨_, hf, _⟩
    all_goals first | exact (List.not_mem_nil hf).elim | unfold Within; decide

end ProvableZdr.Llama2c.Parts.Forward
