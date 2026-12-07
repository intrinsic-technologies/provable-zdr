import ProvableZdr.Llama2c.ChatLoop.HeapRoom
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts
import ProvableZdr.Llama2c.Img.Instrs
import ProvableZdr.Linux.Decode

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng

/-- Instructions in the linked chat function exclude the two allocator
    observations and the exit observation. Callee prefixes are handled separately. -/
theorem siteFactsInsideChat {l ds}
    (lo : 0x405500 ≤ (Machine.ThreadContext.capture (atPrefix l ds)).RIP.toNat)
    (hi : (Machine.ThreadContext.capture (atPrefix l ds)).RIP.toNat < 0x405ba0) :
    SiteFacts l ds := by
  constructor
  · intro pc atPc alloc
    rcases alloc with rfl | rfl <;> rw [atPc.rip] at hi <;> exact absurd hi (by decide)
  · intro atExit
    rw [atExit.rip] at lo
    exact absurd lo (by decide)

theorem siteFactsAtChatEntry {l ds} (entry : SiteBoundary l .chat ds) : SiteFacts l ds := by
  have pc := entry.1.1.1.rip
  apply siteFactsInsideChat <;> rw [pc] <;> decide

private theorem chatOffsets :
    (0 :: Linux.Decode.tableVals Img.Fn.chat.fn.code.offsets).all (fun off =>
      let pc := (Img.place_chat.base + BitVec.ofNat 64 off).toNat
      decide (0x405500 ≤ pc ∧ pc < 0x405ba0)) = true := by decide +kernel

/-- The VM boundary identifies the actual instruction, so internal jumps and
    loop back edges need no separate allocator or exit observations. -/
theorem chatThreadPC {l ds th} (current : ThreadRel Img.instrs 0 th (atPrefix l ds)) (fn : th.fn = "chat") :
    let pc := (Machine.ThreadContext.capture (atPrefix l ds)).RIP.toNat
    0x405500 ≤ pc ∧ pc < 0x405ba0 := by
  obtain ⟨entry,found,rip⟩ := current.boundary.rip
  rw [fn] at found
  have linked : Img.image.entry "chat" = some ⟨Img.Fn.chat.fn,Img.place_chat⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  let j := Img.Fn.chat.fn.code.firsts.get th.label + th.index
  have valid := List.all_eq_true.mp chatOffsets _
    (List.mem_cons.mpr (Linux.Decode.get_mem_vals Img.Fn.chat.fn.code.offsets j))
  have bounds := of_decide_eq_true valid
  change (Machine.ThreadContext.capture (atPrefix l ds)).RIP = Img.place_chat.pc Img.Fn.chat.fn.code j at rip
  dsimp only
  rw [rip]
  exact bounds

theorem siteFactsOfChatThread {l ds th} (current : ThreadRel Img.instrs 0 th (atPrefix l ds)) (fn : th.fn = "chat") : SiteFacts l ds :=
  siteFactsInsideChat (chatThreadPC current fn).1 (chatThreadPC current fn).2

/-- An allocator entry is priced using its actual argument registers. Every
    recorded heap at this prefix must satisfy the numerical chat bound. -/
theorem siteFactsAtChatAllocation {l ds pc} (atPc : AtPC l (atPrefix l ds) pc)
    (alloc : pc = 0x40639d ∨ pc = 0x406040)
    (request : (if pc = 0x406040 then
      (reg (atPrefix l ds) .rdi).toNat * (reg (atPrefix l ds) .rsi).toNat
      else (reg (atPrefix l ds) .rdi).toNat) ≤ 512000)
    (recorded : ∃ H, HeapAt l ds H) (pages : ∀ J, HeapAt l ds J → J.dataPages ≤ 1246890)
    (image : (firstHeap l).dataBase ≤ 3)
    (limit : Main.BuildTokenizerSampler.DataLimitAt (atPrefix l ds).external) : SiteFacts l ds := by
  constructor
  · intro p reached _
    dsimp only
    intro _
    obtain rfl := reached.rip.symm.trans atPc.rip
    exact ⟨recorded, fun J atJ => roomAtChatAllocation atJ (pages J atJ) request image limit⟩
  · intro atExit
    have same := atPc.rip.symm.trans atExit.rip
    rcases alloc with rfl | rfl <;> exact absurd same (by decide)

end ProvableZdr.Llama2c.ChatLoop
