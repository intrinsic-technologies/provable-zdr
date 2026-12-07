import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations


namespace AtFopenSentinels

/-- All writes start above both sentinels and end in user memory. -/
theorem keptSentinels {l : Launch} {ds0} {m mid out : KernelData} {W : List Llama2c.Range}
    (h : ReaderSentinels l ds0 m) (kept : KeptBytes m mid W) (timers : TimersExpired mid out)
    (inj : AllInjective m) (floor : 1705 ≤ (readerSp l ds0).toNat)
    (top : (readerSp l ds0).toNat ≤ Memory.userLimit)
    (bounds : ∀ w ∈ W, (readerSp l ds0).toNat - 96 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ Memory.userLimit) : ReaderSentinels l ds0 out := by
  let sp := readerSp l ds0
  have keep (d : Nat) (lo : 96 < d) (hi : d ≤ 1705) :
      memLoad out (sp - BitVec.ofNat 64 d) 8 = memLoad m (sp - BitVec.ofNat 64 d) 8 := by
    have addr : (sp - BitVec.ofNat 64 d).toNat = sp.toNat - d :=
      rsp_sub_toNat (by dsimp [sp]; omega)
    rw [Musl.memLoad_of_memory timers.memory.1 timers.memory.2.1]
    apply kept.load_disj inj (by dsimp only [sp] at *; rw [addr]; omega)
    intro w hw
    obtain ⟨lower, upper⟩ := bounds w hw
    refine ⟨upper, .inl ?_⟩
    change (sp - BitVec.ofNat 64 d).toNat + 1 ≤ w.1.toNat
    rw [addr]; dsimp only [sp]; omega
  have a : sp + 24 - 1729 = sp - BitVec.ofNat 64 1705 := by bv_omega
  have b : sp + 24 - 1217 = sp - BitVec.ofNat 64 1193 := by bv_omega
  constructor
  · change memLoad out (sp + 24 - 1729) 8 = 0
    rw [a, keep 1705 (by decide) (by decide), ← a]; exact h.first
  · change memLoad out (sp + 24 - 1217) 8 = 0
    rw [b, keep 1193 (by decide) (by decide), ← b]; exact h.second

end AtFopenSentinels

/-- Establish `ReaderSentinels` at the `fopen` entry.

    Proof: `CheckpointSlot.locals.sentinels` (from `cut`) at `ds0`; `timers` only expires timers, and `readerEntryStore` writes only the pushes, the RDX spill and the return word, far above `sp0 - 1193`. -/
theorem atFopenSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.atFopenSentinelsType l := by
  intro ds0 H0 ds y cut _ _ _ _ _ _ timers _ _
  let s := atPrefix l ds0
  let c := checkpointReaderCall s
  let sp := readerSp l ds0
  let top := (reg s .rsp + 24) + 968
  have slot : CheckpointSlot l ds0 H0 s := cut.extra
  have win : Llama2c.Calls.Window s.external top 32712 56 := slot.locals.heap.window
  have eqSp : sp = top - 992 := by change reg s .rsp = _; dsimp only [top]; bv_omega
  have addr : sp.toNat = top.toNat - 992 := by rw [eqSp]; exact win.at_ (k := 992) (by decide)
  have low := win.low
  have high := win.high
  have initial : ReaderSentinels l ds0 s.external :=
    ⟨slot.locals.sentinels.1, slot.locals.sentinels.2⟩
  apply AtFopenSentinels.keptSentinels initial (entryFrame c) timers win.injective
    (show 1705 ≤ sp.toNat by omega) (show sp.toNat ≤ Memory.userLimit by omega)
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  have limits : ∀ k ∈ entryOffsets, 8 ≤ k ∧ k ≤ 96 := by decide
  obtain ⟨klo, khi⟩ := limits k hk
  have hs : c.rsp = sp := (checkpointReaderCall_regs cut).1
  change sp.toNat - 96 ≤ (c.rsp - BitVec.ofNat 64 k).toNat ∧
    (c.rsp - BitVec.ofNat 64 k).toNat + 8 ≤ Memory.userLimit
  rw [hs, rsp_sub_toNat (k := k) (by omega)]
  omega

end ProvableZdr.Llama2c.Parts.Checkpoint
