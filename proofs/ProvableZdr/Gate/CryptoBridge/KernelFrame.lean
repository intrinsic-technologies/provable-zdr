import LinuxUserProofs.Step.DataModel
import LinuxUserProofs.Step.Effect
import LinuxUserProofs.Bridge.Call

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- Each kernel field other than the byte backing is exactly the pre-instruction field.
In particular the task's pending signals and the process's queue and handlers are unchanged. -/
def KernelTables (s u : KernelState) : Prop :=
  u.external = { s.external with backing := u.external.backing }

/-- Allows the projection of any kernel field independent of backing-store writes. -/
theorem KernelTables.project {α : Type} {s u : KernelState} (frame : KernelTables s u)
    (get : KernelData → α)
    (ignores : ∀ k b, get {k with backing := b} = get k) : get u.external = get s.external :=
  (congrArg get frame).trans (ignores _ _)

theorem kernelTables_of_effect {e : Effect} {s u : KernelState} (h : e.Holds s u) :
    KernelTables s u := by
  obtain ⟨b, hb⟩ := h.agrees.grow
  exact hb.trans (by rw [hb])

end ProvableZdr.Gate.CryptoBridge
