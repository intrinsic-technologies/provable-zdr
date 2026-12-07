import ProvableZdr.Llama2c.Musl.Fn.StackWords

/-!
# A caller's stack window, for discharging callee geometry numerically

`Window m rsp below above`: the bytes `[rsp − below, rsp + above)` are readable, the bytes
`[rsp − below, rsp)` are writable (the callee's frames), and every mapped byte resolves
injectively (`AllInjective`). Every stack-geometry leaf of a callee's precondition then reduces to
arithmetic on offsets from `rsp`: `read`, `write`, `apart` and `room` (the `Room n` of
`StackWords`, as `Trinkle.Stack.room`). A window depends only on the address space, so it
survives stores and backing changes (`of_space`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords

structure Window (m : KernelData) (rsp : BitVec 64) (below above : Nat) : Prop where
  low : below ≤ rsp.toNat
  high : rsp.toNat + above ≤ Memory.userLimit
  read : Readable m (rsp - BitVec.ofNat 64 below) (below + above)
  write : Writable code m (rsp - BitVec.ofNat 64 below) below
  injective : AllInjective m

namespace Window

variable {m : KernelData} {rsp : BitVec 64} {below above : Nat}

theorem base (w : Window m rsp below above) :
    (rsp - BitVec.ofNat 64 below).toNat = rsp.toNat - below := rsp_sub_toNat w.low

theorem at_ (w : Window m rsp below above) {k : Nat} (hk : k ≤ below) :
    (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := rsp_sub_toNat (by have := w.low; omega)

/-- `n` bytes at `rsp − k`, inside the window, are readable. -/
theorem readAt (w : Window m rsp below above) {k n : Nat} (hk : k ≤ below) (hn : n ≤ k + above) :
    Readable m (rsp - BitVec.ofNat 64 k) n :=
  w.read.sub (by rw [w.base, w.at_ hk]; omega) (by rw [w.base, w.at_ hk]; have := w.low; omega)

/-- `n` bytes at `rsp − k`, below `rsp`, are writable. -/
theorem writeAt (w : Window m rsp below above) {k n : Nat} (hk : k ≤ below) (hn : n ≤ k) :
    Writable code m (rsp - BitVec.ofNat 64 k) n :=
  w.write.sub (by rw [w.base, w.at_ hk]; omega) (by rw [w.base, w.at_ hk]; have := w.low; omega)

/-- Two numerically disjoint pieces of the window are apart. -/
theorem apartAt (w : Window m rsp below above) {k n k' n' : Nat} (hk : k ≤ below) (hk' : k' ≤ below)
    (hn : n ≤ k + above) (hn' : n' ≤ k' + above) (dis : k' + n ≤ k ∨ k + n' ≤ k') :
    Apart m (rsp - BitVec.ofNat 64 k) n (rsp - BitVec.ofNat 64 k') n' :=
  w.injective.apart (w.readAt hk hn).1 (w.readAt hk' hn').1 (by
    unfold NumDisjoint; dsimp only; rw [w.at_ hk, w.at_ hk']; have := w.low; omega)

/-- A window piece is apart from any range numerically outside it. -/
theorem apartOut (w : Window m rsp below above) {k n : Nat} (hk : k ≤ below) (hn : n ≤ k + above)
    {b : BitVec 64} {len : Nat} (hb : b.toNat + len ≤ Memory.userLimit)
    (dis : rsp.toNat - k + n ≤ b.toNat ∨ b.toNat + len ≤ rsp.toNat - k) :
    Apart m (rsp - BitVec.ofNat 64 k) n b len :=
  w.injective.apart (w.readAt hk hn).1 hb (by unfold NumDisjoint; dsimp only; rw [w.at_ hk]; omega)

theorem slot_eq {n : Nat} (c : Call) (hc : c.rsp = rsp) (i : Fin (n+1)) :
    slot c i = rsp - BitVec.ofNat 64 (8 * i.val) := by rw [← hc]; rfl

/-- **`Room n`** of a call at the window's RSP. -/
theorem room (w : Window m rsp below above) {n : Nat} (c : Call) (hc : c.rsp = rsp) (hm : c.mem = m)
    (fits : 8 * n ≤ below) (top : 8 ≤ above) : Room n c := by
  subst hm
  refine ⟨fun i => ?_, fun i nz => ?_, fun i j ne => ?_⟩
  · rw [slot_eq c hc]; exact w.readAt (by have := i.isLt; omega) (by omega)
  · rw [slot_eq c hc]
    have : i.val ≠ 0 := fun e => nz (Fin.ext e)
    exact w.writeAt (by have := i.isLt; omega) (by omega)
  · rw [slot_eq c hc, slot_eq c hc]
    have : i.val ≠ j.val := fun e => ne (Fin.ext e)
    exact w.apartAt (by have := i.isLt; omega) (by have := j.isLt; omega) (by omega) (by omega) (by omega)

/-- A window depends only on the address space. -/
theorem of_space (w : Window m rsp below above) {m' : KernelData} (hs : Memory.space m' = Memory.space m) :
    Window m' rsp below above :=
  ⟨w.low, w.high, ⟨w.read.1, Accessible.of_space' hs w.read.2⟩,
    ⟨w.write.1, Accessible.of_space' hs w.write.2.1, fun a ha => Apart.of_space' hs (w.write.2.2 a ha)⟩,
    w.injective.of_space hs⟩

/-- A smaller window. -/
theorem shrink (w : Window m rsp below above) {below' above' : Nat} (hb : below' ≤ below) (ha : above' ≤ above) :
    Window m rsp below' above' :=
  ⟨by have := w.low; omega, by have := w.high; omega, w.readAt hb (by omega), w.writeAt hb (by omega), w.injective⟩

/-- The window seen from a lower RSP (a callee's frame). -/
theorem lower (w : Window m rsp below above) {d : Nat} (hd : d ≤ below) :
    Window m (rsp - BitVec.ofNat 64 d) (below - d) (above + d) := by
  have e := w.at_ hd
  have e2 : rsp - BitVec.ofNat 64 d - BitVec.ofNat 64 (below - d) = rsp - BitVec.ofNat 64 below := by
    apply BitVec.eq_of_toNat_eq; rw [rsp_sub_toNat (by rw [e]; have := w.low; omega), e, w.base]; omega
  refine ⟨by rw [e]; have := w.low; omega, by rw [e]; have := w.high; have := w.low; omega, ?_, ?_, w.injective⟩
  · rw [e2]; exact w.read.sub (by omega) (by rw [w.base]; have := w.low; omega)
  · rw [e2]; exact w.write.sub (by omega) (by rw [w.base]; have := w.low; omega)

end Window

end ProvableZdr.Llama2c.Calls
