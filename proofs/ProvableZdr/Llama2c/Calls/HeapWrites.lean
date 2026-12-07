import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites
import ProvableZdr.Mallocng.MemOps
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

/-- A write the heap facts survive. -/
def HeapSafe (H : HeapState) (tp : BitVec 64) (x : Range) : Prop :=
  x.1.toNat + x.2 ≤ Memory.userLimit ∧ (∀ f ∈ H.fields, NumDisjoint f.range x) ∧ NumDisjoint (tp, 8) x

theorem initOfAlloc {E : HeapEnv} {m : KernelData} {H : HeapState} (inv : HeapInv E m H) {p : Ptr} {n : Nat}
    (own : (p, n) ∈ H.allocs) : H.ctx.initDone ≠ 0 := by
  intro z
  obtain ⟨-, -, -, slots, -⟩ := inv.1.empty z
  simp [HeapState.allocs, slots] at own

/-- A write inside a live allocation is safe. -/
theorem allocSafe {E : HeapEnv} {m : KernelData} {H : HeapState} (inv : HeapInv E m H) {tp p : Ptr} {n : Nat}
    (own : (p, n) ∈ H.allocs) {x : Range} (sub : Within x (p, n)) (tpx : NumDisjoint (tp, 8) x)
    (low : x.1.toNat + x.2 ≤ Memory.userLimit) : HeapSafe H tp x :=
  have self (y : Range) : Within y y := ⟨Nat.le_refl _, Nat.le_refl _⟩
  ⟨low, fun f hf => (NumDisjoint.within sub (self _) (inv.1.allocsApart _ own f hf)).symm, tpx⟩

namespace HeapHere
variable {E : HeapEnv} {H : HeapState} {tp : BitVec 64} {keep : List Range} {m : KernelData}
  {rsp : BitVec 64} {below above : Nat}

theorem windowSafe (h : HeapHere E H tp keep m rsp below above) {x : Range} (hx : InWindow rsp below above x) :
    HeapSafe H tp x := by
  have w := h.window
  have off := offWindow h.stackOff w hx
  refine ⟨off.low, fun f hf => fieldApart h.inv.1.layout off hf, ?_⟩
  obtain ⟨j, hj, hn, e⟩ := hx
  have := w.low; have := w.high
  unfold NumDisjoint; dsimp only; rw [e, w.at_ hj]
  rcases h.tpOut.2 with o | o <;> omega

/-- **Safe stores keep the heap facts** once the heap is initialised. -/
theorem keptSafe (h : HeapHere E H tp keep m rsp below above) (init : H.ctx.initDone ≠ 0) {m' : KernelData}
    {W : List Range} (fr : KeptBytes m m' W) (ok : ∀ x ∈ W, HeapSafe H tp x) :
    HeapHere E H tp keep m' rsp below above := by
  have w := h.window
  exact ⟨w.of_space fr.space, ⟨h.inv.1, HeapMem.frame h.inv.2.1 w.injective fr (fun x hx => ⟨(ok x hx).1, (ok x hx).2.1⟩),
    HeapData.of_kept h.inv.2.2 fr⟩, h.sys.of_kept fr, h.errno.of_kept fr w.injective (fun x hx => ⟨(ok x hx).1, (ok x hx).2.2⟩),
    h.tpOut, h.stackOff, h.tpOff, h.errnoOff, fun z => absurd z init, h.keepOff, fun k hk => fr.readable (h.keepMapped k hk)⟩

end HeapHere
end ProvableZdr.Llama2c.Calls
