import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx

/-! # `SessionAtEncoder`

`rbx = 0x44e040` at the encoder start `0x402d7e`: `rbx_session` on the span
`0x402bdf–0x4030d6` of `gate_phase`'s own frame. The statement is
`AttestWalk.SessionAtEncoder`, which it matches definitionally. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl
open Spec Spec.Gate LinuxUser

theorem sessionAtEncoder :
    ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      Control.selected s → s.RIP = 0x402d7e → s.regValue .rbx = 0x44e040 := by
  intro h s w inv active pc
  have n : s.RIP.toNat = 0x402d7e := by rw [pc]; rfl
  exact Sub.Kept.Session.rbx_session inv active (lo := 0x402bdf) (hi := 0x4030d6)
    (by decide +kernel) (by omega) (by omega)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl
