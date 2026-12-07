import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward.ReturnWriteLayout.Footprint

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Return slot and forward writes satisfy Loop.WriteLayout. -/
theorem writeLayout :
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
  Loop.WriteLayout (⟨chatCaller (atPrefix l ds), tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩ : Loop.Context) H touched := by
  intro l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory persistent limit nonNull owned visit
  dsimp only
  have inv := visit.mainHeap.inv
  have stack := selected.stack
  change word regs 4 = Alloc.sp (chatCaller (atPrefix l ds)) at stack
  obtain ⟨_, sp, low, floor, _⟩ := persistent.frameNat
  have high := persistent.window.high
  constructor
  · intro w hw
    rcases ReturnWriteLayout.classify persistent stack owned hw with ⟨lo, hi⟩ | ⟨alloc, _⟩
    · refine ⟨by omega, .inl ⟨by omega, fun r hr => ?_⟩⟩
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := persistent.layout.stackForeign
      rw [persistent.window.base] at fxLo fxHi
      have inside : Within w fx := ⟨by omega, by omega⟩
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ inside (inv.1.regionsForeign r hr fx hfx)
    · exact ⟨allocLow_enc inv alloc, .inr ⟨w, alloc, Nat.le_refl _, Nat.le_refl _⟩⟩
  · intro off bits live w hw
    exact ReturnWriteLayout.callerApart persistent stack owned inv (ReturnWriteLayout.liveSlotFit live) hw
  · intro w hw
    have bound : l.user.length ≤ 510 := l.ok.prompts.2.1
    exact ReturnWriteLayout.callerApart persistent stack owned inv (off := 656) (n := l.user.length + 1) (by omega) hw
  · intro w hw
    rcases ReturnWriteLayout.classify persistent stack owned hw with ⟨lo, hi⟩ | ⟨alloc, size⟩
    · exact allocApartStack_enc persistent inv memory.allocated lo (by omega)
    · apply allocNumDisjoint_enc inv memory.allocated alloc
      intro eq
      exact size (congrArg Prod.snd eq.symm)

end ProvableZdr.Llama2c.Parts.Forward
