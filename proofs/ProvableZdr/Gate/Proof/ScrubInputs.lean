import ProvableZdr.Gate.Proof.ScrubProgress

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem terminal_region {h ctx start count byte} (reg : StosRegion h ctx start count byte)
    (pc : ctx.RIP = ByteScrub.terminal.pc) :
    start = ByteScrub.terminal.dst.toNat ∧ count = ByteScrub.terminal.count ∧ byte = 0 := by
  rcases reg with ⟨bad, _⟩ | ⟨site, same, dst, len, value⟩ | ⟨bad, _⟩
  · exact ((by decide : ByteScrub.terminal.pc.toNat ≠ ReleasePC.recordStos) (pc ▸ bad)).elim
  · have samePC := pc.symm.trans same
    cases site with
    | p256 => exact ((by decide : ByteScrub.terminal.pc ≠ ByteScrub.p256.pc) samePC).elim
    | hkdf => exact ((by decide : ByteScrub.terminal.pc ≠ ByteScrub.hkdf.pc) samePC).elim
    | aes => exact ((by decide : ByteScrub.terminal.pc ≠ ByteScrub.aes.pc) samePC).elim
    | terminal => exact ⟨dst, len, value⟩
  · exact ((by decide : ByteScrub.terminal.pc.toNat ∉
      [ReleasePC.memsetAlign, ReleasePC.memsetWords, ReleasePC.memsetTail]) (pc ▸ bad)).elim

private theorem remaining_terminal (ctx : Machine.ThreadContext)
    (pc : ctx.RIP = ByteScrub.terminal.pc) : stosRemaining ctx = (ctx.get .rcx).toNat := by
  unfold stosRemaining
  rw [pc]
  rfl

private theorem count_cursor {start count dst left : Nat} (lower : start ≤ dst)
    (positive : 0 < left) (total : dst + left = start + count) :
    ∃ n < count, dst = start + n ∧ left = count - n := by
  refine ⟨dst - start, ?_, ?_, ?_⟩ <;> omega

private theorem observed_prefix {s start dst n} (dstAt : dst = start + n)
    (got : filled s start dst 0) : ∀ i < n, memory s pid1 (start+i) 1 = some (octets [0]) := by
  intro i bound
  exact memory_byte (got _ (by omega) (by omega))

/-- Direct inputs to the LinuxUser terminal STOSB step, indexed by the number
of erased bytes. These hold also at the first, positive-count iteration. -/
theorem ScrubProgress.terminalInputs {h s} (scrub : ScrubProgress h s)
    {ctx} (current : scrubContext s = some ctx) (pc : ctx.RIP = ByteScrub.terminal.pc) :
    ∃ n < ByteScrub.terminal.count, (ctx.get .rdi).toNat = ByteScrub.terminal.dst.toNat + n ∧
      (ctx.get .rcx).toNat = ByteScrub.terminal.count - n ∧ (ctx.get .rax).toNat.toUInt8 = 0 ∧
      (∀ j < n, memory s pid1 (ByteScrub.terminal.dst.toNat + j) 1 = some (octets [0])) ∧
      ∃ old, memory s pid1 (ByteScrub.terminal.dst.toNat + n) 1 = some (octets [old]) := by
  obtain ⟨start, count, byte, p⟩ := scrub.stos ctx current (by rw [pc]; decide)
  obtain ⟨dstBase, length, value⟩ := terminal_region p.region pc
  have positive := p.fixedPositive (.inr ⟨.terminal, pc⟩)
  have remaining := p.remaining
  rw [remaining_terminal ctx pc] at remaining
  obtain ⟨n, bound, dstAt, left⟩ := count_cursor p.lower positive remaining
  have width : 0 < stosWidth ctx.RIP.toNat := by rw [pc]; decide
  have fill : (ctx.get .rax).toNat.toUInt8 = byte := by simpa using p.fillByte 0 width
  have erasedBytes := observed_prefix dstAt (value ▸ p.observed)
  obtain ⟨old, read⟩ := Option.isSome_iff_exists.mp (p.nextReadable positive 0 width)
  have next := memory_byte (by simpa only [Nat.add_zero, dstAt] using read)
  exact dstBase ▸ length ▸ ⟨n, bound, dstAt, left, fill.trans value, erasedBytes, old, next⟩

end ProvableZdr.Gate.Proof.Control
