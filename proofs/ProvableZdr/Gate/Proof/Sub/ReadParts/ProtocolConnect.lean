import ProvableZdr.Gate.Proof.Machine.Invariant

/-! # The session's port-5000 connect at the record point

`Extra.SessionConnected h` (the observed connect to port 5000 is in `h`) is the last conjunct of
`Extra.HeaderPrepAt`, carried by `InvariantExtra.session` at every PID-1 context in the header setup
(`0x400b5d .. 0x400b6f`). It depends only on the history, so `SessionConnected.mono` carries it to
any later history. -/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser

/-- At a PID-1 context (live or parked) in the header setup, the session's connect is observed. -/
theorem sessionConnected_of_context {h s w ctx} (inv : Invariant installed h s w)
    (visible : Control.scrubContext s = some ctx) (member : ctx.RIP.toNat ∈ Extra.headerPcs) :
    Extra.SessionConnected h := by
  obtain ⟨_, _, _, _, _, _, _, connected⟩ := inv.extra.session ctx visible member
  exact connected

/-- At the record point (PID 1 selected at `0x400b5d`), the session's connect is observed. -/
theorem sessionConnected_at_record {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x400b5d) : Extra.SessionConnected h := by
  have rip : (Machine.ThreadContext.capture s).RIP.toNat = 0x400b5d := by
    show s.RIP.toNat = 0x400b5d
    rw [pc]; rfl
  exact sessionConnected_of_context inv (Control.activeContext sel.1 sel.2) (by rw [rip]; decide)

end ProvableZdr.Gate.Proof.ReadParts
