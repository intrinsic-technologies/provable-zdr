import ProvableZdr.Mallocng.AllocSlot.MapSizeHead
import ProvableZdr.Mallocng.MemRelease
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective KeptBytes)

/-- During sizing, musl writes only unpinned bytes of the malloc context.
The same frame covers a single counter write and the 32-byte reset loop. -/
structure CounterState (E : HeapEnv) (H : HeapState) (entry now : KernelData) : Prop where
  inv : HeapInv E now H
  inj : AllInjective now
  kept : KeptBytes entry now [(ctxAddr, ctxSize)]

theorem CounterState.start {E H m} (inv : HeapInv E m H) (inj : AllInjective m) : CounterState E H m m :=
  ⟨inv, inj, .refl _ _⟩

theorem CounterState.put {E H before m} (state : CounterState E H before m) {k : Nat}
    (low : 0x1d0 ≤ k) (high : k < 0x398) (v : BitVec 8) :
    CounterState E H before (memStore m (ctxAddr + BitVec.ofNat 64 k) v) := by
  have put := KeptBytes.store m (ctxAddr + BitVec.ofNat 64 k) v
  have addr : (ctxAddr + BitVec.ofNat 64 k).toNat = ctxAddr.toNat + k := toNat_add_small (by rw [ctxAddr_toNat]; omega)
  exact ⟨⟨state.inv.1, HeapMem.ctxScratch state.inv.1.layout state.inv.2.1 state.inj low (by change k+1 ≤ 0x398; omega) v,
      state.inv.2.2.of_kept put⟩, state.inj.of_space put.space, state.kept.extend put (List.mem_singleton_self _)
      (by rw [addr]; omega) (by rw [addr]; unfold ctxSize; omega) (by decide)⟩

theorem CounterState.byte {E H before m} (state : CounterState E H before m) (code : E.code = image.code)
    (k : Nat) (limit : k < ctxSize) :
    Readable m (ctxAddr + BitVec.ofNat 64 k) 1 ∧ Writable image.code m (ctxAddr + BitVec.ofNat 64 k) 1 := by
  have addr : (ctxAddr + BitVec.ofNat 64 k).toNat = ctxAddr.toNat + k := toNat_add_small (by
    rw [ctxAddr_toNat]; unfold ctxSize at limit; omega)
  rw [← code]
  exact ⟨state.inv.2.1.ctxRW.1.sub (by rw [addr]; omega) (by rw [addr]; omega),
    state.inv.2.1.ctxRW.2.sub (by rw [addr]; omega) (by rw [addr]; omega)⟩

/-- Until the size reduction starts, RBX retains the original group count. -/
def CounterRegs (v w : Regs) : Prop := word w 3 = word v 3 ∧ MapPlanKeeps v w

theorem CounterRegs.trans {v w z} (first : CounterRegs v w) (second : CounterRegs w z) : CounterRegs v z :=
  ⟨second.1.trans first.1, first.2.trans second.2⟩

def unmapSeq (i : Nat) : BitVec 64 := ctxAddr + BitVec.ofNat 64 (0x350 + i)

theorem unmapSeq_add (i n : Nat) : unmapSeq i + BitVec.ofNat 64 n = unmapSeq (i + n) := by
  simp only [unmapSeq, ← BitVec.ofNat_add, BitVec.add_assoc, Nat.add_assoc]

end ProvableZdr.Mallocng.AllocSlot
