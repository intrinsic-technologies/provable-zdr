import ProvableZdr.Llama2c.Main.Exit.Cells

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete
open Llama2c.Calls

/-- The native activation uses the register bank and kernel of the reached exit PC. -/
def activation (s : KernelState) : Call :=
  ⟨argsOf (Machine.ThreadContext.capture s), s.external⟩

theorem nativeEntry {l : Launch} {s : KernelState}
    (here : Here Concrete.carry l .exit s) :
    (word (activation s).args 7 = 0) ∧
    (∃ c : Musl.ExitCall, c.args = (activation s).args ∧ c.mem = s.external ∧
      Exit.Entry c ∧ Exit.History.Geometry [] c) ∧
      Musl.Stdio.StackApart s.external [] [exitStack (activation s)] := by
  have ready := cellsAtCut here
  obtain ⟨ds, H, _, rfl, cut⟩ := here.2.1
  let s := atPrefix l ds
  have h : Llama2c.Main.Cleanup.Resources l s (reg s .rsp - 968) := cut.extra
  have sp : (activation s).rsp = reg s .rsp := by
    unfold activation Call.rsp word
    rw [argsOf_get]
    rfl
  have window : Window s.external (activation s).rsp 32712 56 := by
    simpa only [sp, BitVec.sub_add_cancel] using h.window
  have bottom : 0x419000 ≤ (activation s).rsp.toNat - 2208 := by
    have floor := h.stackBase
    simp only [BitVec.sub_add_cancel] at floor
    rw [sp]
    exact Nat.le_trans floor (Nat.sub_le_sub_left (by decide : 2208 ≤ 32712) _)
  constructor
  · change word (argsOf (Machine.ThreadContext.capture s)) 7 = 0
    unfold word
    rw [argsOf_get]
    exact here.1.2.1.1
  · exact Llama2c.ReadCheckpoint.physicalExitFootprint (caller := activation s)
      (files := []) (above := 56) (window.shrink (by decide) (by decide))
      bottom h.fs ⟨h.errno.1, h.errno.2.1⟩ ready (by simp) (by simp)

end ProvableZdr.Llama2c.Main.Exit
