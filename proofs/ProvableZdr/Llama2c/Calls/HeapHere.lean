import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Mallocng.AuxvFrame
import ProvableZdr.Llama2c.Calls.HeapFields
import ProvableZdr.Llama2c.Calls.ErrorRoom

/-!
# The heap facts a caller holds, carried to a nested allocator call

`HeapHere E H tp keep m rsp below above`: at memory `m`, with the stack window
`[rsp − below, rsp + above)`, the heap invariant, the kernel facts, `errno` readiness, the window and
`errno` apart from the heap, the auxiliary vector apart from the window, and the kept ranges
mapped and apart from the heap and `errno`.

It survives stores inside the window (`kept`) and kernel steps that keep memory (`same`, given
readiness and the current process), and gives A's `HeapPre` at an allocator call whose RSP is
inside the window with the entry point’s scratch below it (`pre`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ProvableZdr.Mallocng

namespace HeapHere
variable {E : HeapEnv} {H : HeapState} {tp : BitVec 64} {keep : List Range} {m : KernelData}
  {rsp : BitVec 64} {below above : Nat}

/-- A range numerically disjoint from the window is disjoint from every piece of it. -/
theorem disjointPiece (w : Window m rsp below above) {y : Range} (d : NumDisjoint y (windowRange rsp below above))
    {x : Range} (hx : InWindow rsp below above x) : NumDisjoint y x :=
  NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (within w hx) d

theorem auxv_kept (w : Window m rsp below above) {m' : KernelData} {W : List Range} (fr : KeptBytes m m' W)
    (inside : ∀ x ∈ W, InWindow rsp below above x) (a : AuxvIn (windowRange rsp below above) m) :
    AuxvIn (windowRange rsp below above) m' := by
  obtain ⟨rd, d, aux, len, ⟨r1, r2, r3⟩, d2, rnd⟩ := a
  have lowW (x : Range) (hx : x ∈ W) : x.1.toNat + x.2 ≤ Memory.userLimit := by
    obtain ⟨j, hj, hn, e⟩ := inside x hx; rw [e, w.at_ hj]; have := w.high; have := w.low; omega
  have keepAt {b b' : BitVec 64} {len' : Nat} {n : Nat} (low : b.toNat + n / 8 ≤ Memory.userLimit)
      (sub : Within (b, n / 8) (b', len')) (dis : NumDisjoint (b', len') (windowRange rsp below above)) :
      memLoad m' b n = memLoad m b n :=
    fr.load_disj w.injective low (fun x hx => ⟨lowW x hx, NumDisjoint.within sub ⟨Nat.le_refl _, Nat.le_refl _⟩
      (disjointPiece w dis (inside x hx))⟩)
  have e := keepAt (b := libcAuxvAddr) (n := 64) rd.1 ⟨Nat.le_refl _, Nat.le_refl _⟩ d
  refine ⟨fr.readable rd, d, aux, len, ?_, by rw [e]; exact d2, fun x hx h25 => ⟨fr.readable (rnd x hx h25).1, (rnd x hx h25).2⟩⟩
  rw [e]
  have base := r1.1
  refine ⟨fr.readable r1, fun i hi => ?_, ?_⟩
  · obtain ⟨q1, q2, q3, q4, q5⟩ := r2 i hi
    have a1 := toNat_add_ofNat base (show 16 * i < 16 * aux.length + 8 by omega)
    have a2 := toNat_add_ofNat base (show 16 * i + 8 < 16 * aux.length + 8 by omega)
    refine ⟨q1, q2, q3, (keepAt (by rw [a1]; omega) (by unfold Within; dsimp only; rw [a1]; omega) d2).trans q4,
      (keepAt (by rw [a2]; omega) (by unfold Within; dsimp only; rw [a2]; omega) d2).trans q5⟩
  · have a3 := toNat_add_ofNat base (show 16 * aux.length < 16 * aux.length + 8 by omega)
    exact (keepAt (by rw [a3]; omega) (by unfold Within; dsimp only; rw [a3]; omega) d2).trans r3

/-- **A kernel step that keeps memory keeps the heap facts**, given readiness and the process. -/
theorem same (h : HeapHere E H tp keep m rsp below above) {m' : KernelData} (s : SameMem m m')
    (ready : Musl.CallsReady m') (proc : m'.currentProcess? = m.currentProcess?) :
    HeapHere E H tp keep m' rsp below above :=
  ⟨h.window.of_space s.mspace, s.heapInv h.inv, s.heapSys h.sys ready proc, s.errnoOk h.errno, h.tpOut, h.stackOff,
    h.tpOff, h.errnoOff, fun z => (h.auxv z).transfer (fun rd _ => s.readable rd) (fun {_ _ a} _ _ _ => s.load a 64), h.keepOff, fun k hk => s.readable (h.keepMapped k hk)⟩


end HeapHere

end ProvableZdr.Llama2c.Calls
