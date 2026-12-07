import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

/-!
# Live allocations against foreign ranges

The heap-geometry leaves of `fopen`/`fclose` relate a live allocation (the new FILE `p`, from
`HeapPost`) to the caller's stack, the image's globals and TLS. Every live allocation lies in a
group region (`allocsGroup`), and every region is numerically disjoint from the heap
environment's foreign ranges (`regionsForeign`). So a live allocation is numerically disjoint
from any range inside a foreign range (`alloc_foreign`), and, under `AllInjective`, apart from it
(`alloc_apart`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img ProvableZdr.Llama2c.Musl.Stdio

theorem alloc_foreign {E : Mallocng.HeapEnv} {m : KernelData} {H : Mallocng.HeapState}
    (inv : Mallocng.HeapInv E m H) {a : Llama2c.Range} (ha : a ∈ H.allocs) {b : BitVec 64} {len : Nat}
    (f : FileHeap.Foreign E b len) : NumDisjoint a (b, len) := by
  obtain ⟨r, hr, -, lo, hi⟩ := inv.1.allocsGroup a ha
  obtain ⟨x, hx, xlo, xhi⟩ := f
  have d := inv.1.regionsForeign r hr x hx
  unfold NumDisjoint at d ⊢
  change r.base.toNat + r.len ≤ x.1.toNat ∨ x.1.toNat + x.2 ≤ r.base.toNat at d
  dsimp only
  omega

theorem alloc_apart {E : Mallocng.HeapEnv} {m : KernelData} {H : Mallocng.HeapState}
    (inv : Mallocng.HeapInv E m H) (inj : AllInjective m) {a : Llama2c.Range} (ha : a ∈ H.allocs)
    (hlow : a.1.toNat + a.2 ≤ Memory.userLimit) {b : BitVec 64} {len : Nat}
    (hb : b.toNat + len ≤ Memory.userLimit) (f : FileHeap.Foreign E b len) : Apart m a.1 a.2 b len :=
  inj.apart hlow hb (alloc_foreign inv ha f)

/-- A piece of the window inside one foreign range. -/
theorem Window.foreignAt {m rsp below above} (w : Window m rsp below above) {E : Mallocng.HeapEnv}
    (f : FileHeap.Foreign E (rsp - BitVec.ofNat 64 below) (below + above)) {k n : Nat} (hk : k ≤ below)
    (hn : n ≤ k + above) : FileHeap.Foreign E (rsp - BitVec.ofNat 64 k) n := by
  obtain ⟨x, hx, lo, hi⟩ := f
  refine ⟨x, hx, ?_, ?_⟩ <;> rw [w.at_ hk] <;> rw [w.base] at lo hi <;> have := w.low <;> omega

end ProvableZdr.Llama2c.Calls
