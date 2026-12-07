import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Prove sampler values, readability and separation. -/
theorem sampler {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    Readable v.store (word v.regs 13) 20 ∧ memLoad v.store (word v.regs 13 + 16) 32 = 0 ∧
      memLoad v.store (word v.regs 13) 32 = 32000 ∧
      Projection.Outside (word v.regs 13, 20) ([(word v.regs 4 - 8, 8)] ++ a.writable) := by
  let base := mainBase v.entry
  let top := base + 968
  have win : Llama2c.Calls.Window v.store top 32712 56 := geo.window
  have sampled : word v.regs 13 = base + 48 := by
    calc
      _ = word (chatCaller v.entry).args 2 := v.selected.sampler
      _ = reg v.entry .rdx := by simp only [chatCaller, word, argsOf_get]; rfl
      _ = _ := (chatEntryRegs v.cut).2.2.1
  have samplerAddr : base + 48 = top - BitVec.ofNat 64 920 := by dsimp only [top]; bv_omega
  have stack : word v.regs 4 = top - BitVec.ofNat 64 3352 :=
    v.selected.stack.trans (chatCaller_sp_eq v.entry)
  have tempAddr : base + 48 + 16 = base + 64 := by bv_omega
  have lowWord : memLoad v.store (base + 64) 32 =
      (memLoad v.store (base + 64) 64).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [memLoad, List.range, List.range.loop, hi]
  dsimp only
  rw [sampled]
  refine ⟨samplerAddr ▸ win.readAt (by decide) (by decide), ?_, v.persistent.samplerFields.vocab, ?_⟩
  · rw [tempAddr, lowWord, v.persistent.samplerFields.options]
    decide
  · intro w hw
    change w ∈ (_, 8) :: (_, 488) :: List.map _ ProvableZdr.Llama2c.RunState.Field.all at hw
    rw [samplerAddr]
    have stackRange (d n : Nat) (hd : d ≤ 32712) (hn : n ≤ d - 920) (above : 920 ≤ d) :
        (top - BitVec.ofNat 64 d).toNat + n ≤ Memory.userLimit ∧
        NumDisjoint (top - BitVec.ofNat 64 920, 20) (top - BitVec.ofNat 64 d, n) := by
      have dNat := win.at_ hd
      have sNat := win.at_ (k := 920) (by decide)
      have := win.low
      have := win.high
      exact ⟨by omega, Or.inr (by dsimp only; omega)⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [stack, show top - BitVec.ofNat 64 3352 - 8 = top - BitVec.ofNat 64 3360 by bv_omega]
      exact stackRange 3360 8 (by decide) (by decide) (by decide)
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [stack, show top - BitVec.ofNat 64 3352 - 496 = top - BitVec.ofNat 64 3848 by bv_omega]
      exact stackRange 3848 488 (by decide) (by decide) (by decide)
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hw
    have nz := (owned f).1
    exact ⟨(geo.sRW f nz).2.2,
      (Llama2c.Calls.HeapHere.disjointPiece win (geo.sDisjWin f nz) (x := (top - BitVec.ofNat 64 920, 20))
        ⟨920, by decide, by change 20 ≤ 920 + 56; decide, rfl⟩).symm⟩

end ProvableZdr.Llama2c.Parts.Forward
