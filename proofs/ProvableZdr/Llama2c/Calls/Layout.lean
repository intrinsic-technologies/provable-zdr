import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Musl.Stdio.ModeFrame

/-!
# `ModeSearch.Layout` from a stack window

The public open entries (`fopen`, `__fdopen`) and the FILE header room ask for
`ModeSearch.Layout n c mode`: the `Room n` of the call, the `"rb"` literals, and the mode string
and `strchr` table apart from the `n + 1` slots. With a window and the literals outside it
numerically, `layout` gives it.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords ProvableZdr.Llama2c.Musl.Stdio

/-- A range numerically outside the window `[rsp − below, rsp + above)`. -/
def Outside (rsp : BitVec 64) (below above : Nat) (b : BitVec 64) (len : Nat) : Prop :=
  b.toNat + len ≤ Memory.userLimit ∧ (b.toNat + len ≤ rsp.toNat - below ∨ rsp.toNat + above ≤ b.toNat)

theorem Window.apartSlot {m rsp below above} (w : Window m rsp below above) {n : Nat} (c : Call)
    (hc : c.rsp = rsp) (fits : 8 * n ≤ below) (top : 8 ≤ above) {b : BitVec 64} {len : Nat}
    (out : Outside rsp below above b len) (i : Fin (n+1)) : Apart m b len (slot c i) 8 := by
  rw [Window.slot_eq c hc]
  apply Apart.symm
  have := i.isLt
  exact w.apartOut (by omega) (by omega) out.1 (by have := w.low; rcases out.2 with h | h <;> omega)

/-- **The open entries' layout** at a window. -/
theorem layout {m rsp below above} (w : Window m rsp below above) {n : Nat} (c : Call)
    (hc : c.rsp = rsp) (hm : c.mem = m) (fits : 8 * n ≤ below) (top : 8 ≤ above) {mode : BitVec 64}
    (lit : ModeSearch.Literals m mode) (table : Outside rsp below above ModeSearch.allowed 8)
    (str : Outside rsp below above mode 10) : ModeSearch.Layout n c mode := by
  subst hm
  exact ⟨w.room c hc rfl fits top, lit, w.apartSlot c hc fits top table, w.apartSlot c hc fits top str⟩

end ProvableZdr.Llama2c.Calls
