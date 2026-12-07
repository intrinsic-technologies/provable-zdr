import ProvableZdr.Llama2c.Parts.Forward
import ProvableZdr.Llama2c.ChatLoop.EncodeHeap

namespace ProvableZdr.Llama2c.Parts.Forward.ReturnWriteLayout

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng Llama2c.ChatLoop Musl.Stdio

/-- Stack writes end at the selected RSP. Every other write is an entire
    run-state allocation, whose size distinguishes it from the token array. -/
theorem classify {l entry regs k H} (p : ChatPersistent l entry k)
    (stack : word regs 4 = Alloc.sp (chatCaller entry))
    (owned : Parts.Forward.RunBuffersOwned entry k H) {w : Range}
    (mem : w ∈ [(word regs 4 - 8, 8)] ++ Parts.Forward.positionWrites entry regs k) :
    ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat) ∨
    (w ∈ H.allocs ∧ w.2 ≠ 4608) := by
  have low := p.window.low
  have sp := p.frameNat.2.1
  have sub (d : Nat) (fit : 3352 + d ≤ 32712) :
      (word regs 4 - BitVec.ofNat 64 d).toNat = (mainBase entry + 968).toNat - (3352 + d) := by
    let top := mainBase entry + 968
    have rsp : word regs 4 = top - BitVec.ofNat 64 3352 := stack.trans (chatCaller_sp_eq entry)
    have eq (x : BitVec 64) : x - BitVec.ofNat 64 3352 - BitVec.ofNat 64 d =
        x - BitVec.ofNat 64 (3352 + d) := by rw [BitVec.ofNat_add]; bv_omega
    rw [rsp, eq]
    exact p.window.at_ fit
  simp only [List.singleton_append, Parts.Forward.positionWrites, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | ⟨f, _, rfl⟩
  · have addr := sub 8 (by decide)
    left
    change _ ≤ (word regs 4 - 8).toNat ∧ (word regs 4 - 8).toNat + 8 ≤ _
    change (word regs 4 - 8).toNat = _ at addr
    omega
  · have addr := sub 496 (by decide)
    left
    change _ ≤ (word regs 4 - 496).toNat ∧ (word regs 4 - 496).toNat + 488 ≤ _
    change (word regs 4 - 496).toNat = _ at addr
    omega
  · exact .inr ⟨(owned f).2, by change f.bytes ≠ 4608; cases f <;> decide⟩

theorem callerApart {l entry regs k H} (p : ChatPersistent l entry k)
    (stack : word regs 4 = Alloc.sp (chatCaller entry))
    (owned : Parts.Forward.RunBuffersOwned entry k H) (inv : HeapInv (heapEnv l) k H)
    {off n : Nat} (fit : off + n ≤ 2384) {w : Range}
    (mem : w ∈ [(word regs 4 - 8, 8)] ++ Parts.Forward.positionWrites entry regs k) :
    NumDisjoint (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off, n) w := by
  obtain ⟨_, sp, low, _, _⟩ := p.frameNat
  have high := p.window.high
  have addr := toNat_add_ofNat (a := Alloc.sp (chatCaller entry)) (n := 2385)
    (by omega) (show off < 2385 by omega)
  rcases classify p stack owned mem with ⟨_, hi⟩ | ⟨alloc, _⟩
  · exact .inr (by dsimp only; omega)
  · apply NumDisjoint.symm
    apply allocApartStack_enc p inv alloc <;> dsimp only <;> omega

theorem liveSlotFit {off bits} (h : Loop.liveSlot off bits) : off + bits / 8 ≤ 2384 := by
  rcases h with hs | ⟨rfl, hw⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
    omega
  · rcases hw with rfl | rfl | ⟨i, rfl⟩ <;> omega

end ProvableZdr.Llama2c.Parts.Forward.ReturnWriteLayout
