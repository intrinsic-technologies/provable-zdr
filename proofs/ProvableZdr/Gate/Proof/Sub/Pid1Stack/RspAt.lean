import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds

/-! # PID 1's stack pointer at a selected PC

`Pid1RspBounds` puts a selected PID 1's `RSP` in the generated interval of its RIP. At the
header read `0x400b79` (`gate_main`, depth fixed) the interval is the single point `0x44bfa0`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census

namespace Sub.Pid1Stack

/-- A selected PID 1's `RSP` lies in the generated interval of its RIP. -/
theorem rsp_in_of_selected {h : List Edge} {s : KernelState} (b : Pid1RspBounds h s)
    (sel : Control.selected s) :
    (rspIn s.RIP.toNat).1 ≤ (s.regValue .rsp).toNat ∧ (s.regValue .rsp).toNat ≤ (rspIn s.RIP.toNat).2 :=
  rspIn_ctx (b.visible _ (Control.activeContext sel.1 sel.2)).1

/-- At the header read `0x400b79` a selected PID 1 has `RSP = 0x44bfa0`. -/
theorem rsp_at_headerRead {h : List Edge} {s : KernelState} (b : Pid1RspBounds h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400b79) :
    (s.regValue .rsp).toNat = 0x44bfa0 := by
  have r := rsp_in_of_selected b sel
  rw [pc] at r
  have e : rspIn 0x400b79 = (0x44bfa0, 0x44bfa0) := by decide
  rw [e] at r
  omega

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
