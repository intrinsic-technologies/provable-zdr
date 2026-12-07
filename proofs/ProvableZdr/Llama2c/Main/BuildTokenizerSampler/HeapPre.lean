import ProvableZdr.Llama2c.Calls.SlotLayout

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ProvableZdr.Mallocng

/-- A range that is a piece of the window `[rsp − below, rsp + above)`. -/
def InWindow (rsp : BitVec 64) (below above : Nat) (x : Range) : Prop :=
  ∃ k, k ≤ below ∧ x.2 ≤ k + above ∧ x.1 = rsp - BitVec.ofNat 64 k

namespace HeapHere
variable {E : HeapEnv} {H : HeapState} {tp : BitVec 64} {keep : List Range} {m : KernelData}
  {rsp : BitVec 64} {below above : Nat}

theorem within (w : Window m rsp below above) {x : Range} (hx : InWindow rsp below above x) :
    Within x (windowRange rsp below above) := by
  obtain ⟨k, hk, hn, e⟩ := hx
  unfold Within; rw [e]; dsimp only; rw [w.at_ hk, w.base]; have := w.low; omega

theorem offWindow (h : OffHeapRange H (windowRange rsp below above)) (w : Window m rsp below above)
    {x : Range} (hx : InWindow rsp below above x) : OffHeapRange H x := by
  have wi := within w hx
  have self (y : Range) : Within y y := ⟨Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨by have := h.low; unfold Within at wi; omega, fun r hr => NumDisjoint.within (self _) wi (h.regions r hr),
    NumDisjoint.within (self _) wi h.ctx, fun f hf => NumDisjoint.within (self _) wi (h.statics f hf)⟩

/-- **A's `HeapPre`** at an allocator call `d` whose RSP is `rsp − k`, with the scratch below it
inside the window. -/
theorem pre (h : HeapHere E H tp keep m rsp below above) (codeEq : E.code = code) {d : Call} (hm : d.mem = m) {k depth : Nat}
    (sp : d.rsp = rsp - BitVec.ofNat 64 k) (hk : k + depth ≤ below) (top : 8 ≤ above)
    (ret : d.Returnable) (fs : word d.args 53 = tp) (df : d.args[22].get 1 = 0)
    (rspAlign : d.rsp.toNat % 16 = 8)
    (errnoOut : Outside rsp below above (errnoAddr tp) 4)
    {request : Option Nat} (room : ∀ n, request = some n → n ≤ 9223372036854771710 → DataRoom m H (Budget.need n))
    (keepScratch : ∀ x ∈ keep, NumDisjoint x (rsp - BitVec.ofNat 64 (k + depth), depth)) :
    HeapPre ⟨d, E, H, tp, keep⟩ d.args d.mem depth request := by
  subst hm
  have w := h.window
  have sb : scratchBase ⟨d, E, H, tp, keep⟩ depth = rsp - BitVec.ofNat 64 (k + depth) := by
    unfold scratchBase; change d.rsp - _ = _; rw [sp, BitVec.sub_sub, BitVec.ofNat_add]
  have inS : InWindow rsp below above (rsp - BitVec.ofNat 64 (k + depth), depth) :=
    ⟨k + depth, hk, by dsimp only; omega, rfl⟩
  have offS := offWindow h.stackOff w inS
  have sub : Within (rsp - BitVec.ofNat 64 (k + depth), depth + 8) (windowRange rsp below above) := by
    unfold Within; dsimp only; rw [w.at_ hk, w.base]; have := w.low; omega
  refine ⟨⟨rfl, rfl⟩, ret, w.injective, h.inv, h.errno, fs, df, ⟨?_, ?_, ?_⟩, ?_, h.keepMapped, ?_, h.sys, ?_, rspAlign, ?_, codeEq, room⟩
  · change depth ≤ d.rsp.toNat; rw [sp, w.at_ (by omega)]; have := w.low; omega
  · rw [sb]; exact w.readAt (n := depth) hk (by omega)
  · rw [sb]; show Writable E.code _ _ _; rw [codeEq]; exact w.writeAt (n := depth) hk (by omega)
  · intro x hx
    obtain ⟨r1, r2, r3⟩ := h.keepOff x hx
    refine ⟨r1, r2, fun s hs => ?_⟩
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact r3
    · rw [sb]; exact keepScratch x hx
  · intro s hs
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨h.tpOff.ctx.symm, h.tpOff.regions, h.tpOff.statics⟩
    · have retOff := offWindow h.stackOff w (x := (d.rsp, 8)) ⟨k, by omega, by dsimp; omega, sp⟩
      exact ⟨retOff.ctx.symm, retOff.regions, retOff.statics⟩
    · exact ⟨h.errnoOff.ctx.symm, h.errnoOff.regions, h.errnoOff.statics⟩
    · rw [sb]; exact ⟨offS.ctx.symm, offS.regions, offS.statics⟩
  · intro z
    have a := h.auxv z
    unfold AuxvOk; rw [sb]
    exact a.window sub
  · rw [sb]
    have apart {p : BitVec 64} {n : Nat} (out : Outside rsp below above p n) :
        NumDisjoint (p, n) (windowRange rsp below above) := by
      unfold NumDisjoint
      simp only [w.base]
      have := w.low
      rcases out.2 with lo | hi <;> omega
    exact ⟨NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub (apart h.tpOut),
      NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub (apart errnoOut)⟩

end HeapHere

end ProvableZdr.Llama2c.Calls
